"""make_batch.py DATA MODULE OUT, or make_batch.py DATA @NAMES OUT: writes the Lean text of EQCZ.CCert.<chart>_k0_b<nnn> to OUT/EQCZ/CCert/.

DATA/modules.tsv    module TAB cell:path cell:path ..      the certificates of the module, in order.  cell = number of a cell of the chart, path = the halvings
                    that lead from the cell to the box of the certificate, one digit a step, '-' for the cell itself
DATA/cells.tsv.xz   chart TAB cell TAB six edges (lam, p1, p2) TAB fourteen numbers: a start value for the seven unknowns at the middle of the cell
NAMES is a file with one module a line; LANES=<n> processes work on it (else one a processor).

How a certificate is made (every step in a fixed order, in decimal arithmetic with 34 digits, so that the last digit repeats everywhere):
  1. from the start value of the cell Newton's method goes to the root at the middle of the cell, then to the middle of the first half, and so on to the box;
  2. at the root: the first derivatives V of the root by the parameters, the inverse Y of the matrix of derivatives, and the derivatives Y1 of Y along the
     root (a difference quotient with step 10^-12);
  3. all of them are rounded to whole numbers at the scale 2^80;
  4. the radii rR, rI grow until the test of the Lean checker (kcheckT, computed here with the same whole numbers by exact_test.py) passes;
  5. the 860 whole numbers of the certificate are packed into one natural number, W bits each; W is the same for the certificates of a module."""
import importlib, lzma, os, sys
sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
import exact_slopes as ES
import exact_test as ET

K, N, SC = 3, 7, ET.SC
KINDS = ('PLAIN', 'PLSE', 'PLSD', 'COLL')
CHARTS = {}


def chart(name):
    """the functions of the chart and the slopes of its rows"""
    if name not in CHARTS:
        m = importlib.import_module('chart_' + name)
        table = {}
        m.ROWS = [ES.share(r, table) for r in m.ROWS]
        CHARTS[name] = (m, [[ES.share(ES.slope3(m.ROWS[a], K + j, K + N), table) for j in range(N)] for a in range(N)])
    return CHARTS[name]


def newton(m, p, x0):
    x = mp.matrix([mp.mpc(z) for z in x0])
    for _ in range(60):
        Fv = mp.matrix(m.F(*p, *x))
        J = mp.matrix(m.Jx(*p, *x))
        dx = mp.lu_solve(J, Fv)
        x = x - dx
        if mp.norm(dx, mp.inf) < mp.mpf(10) ** -30 * (1 + mp.norm(x, mp.inf)):
            return x
    raise SystemExit('Newton does not settle')


def realify(A):
    R = mp.matrix(2 * N, 2 * N)
    for i in range(N):
        for j in range(N):
            R[i, j] = mp.re(A[i, j])
            R[i, N + j] = -mp.im(A[i, j])
            R[N + i, j] = mp.im(A[i, j])
            R[N + i, N + j] = mp.re(A[i, j])
    return R


def nint(x):
    return int(mp.nint(x * SC))


def middle(box):
    return [(mp.mpf(lo) + mp.mpf(hi)) / 2 for lo, hi in box]


def certificate(m, slopes, box, start):
    pcf = middle(box)
    hf = [(mp.mpf(hi) - mp.mpf(lo)) / 2 for lo, hi in box]
    pc, h = [nint(x) for x in pcf], [nint(x) for x in hf]
    assert all(mp.mpf(pc[t]) == pcf[t] * SC and mp.mpf(h[t]) == hf[t] * SC for t in range(K)), 'an edge is no fraction with a power of 2 below'
    xc = newton(m, pcf, start)
    Ji = mp.inverse(mp.matrix(m.Jx(*pcf, *xc)))
    dx = -(Ji * mp.matrix(m.Jp(*pcf, *xc)))
    eps = mp.mpf(10) ** -12
    dY = []
    for t in range(K):
        pp, pm = list(pcf), list(pcf)
        pp[t] += eps
        pm[t] -= eps
        xp = [xc[j] + eps * dx[j, t] for j in range(N)]
        xm = [xc[j] - eps * dx[j, t] for j in range(N)]
        dJ = (mp.matrix(m.Jx(*pp, *xp)) - mp.matrix(m.Jx(*pm, *xm))) / (2 * eps)
        dY.append(realify(-(Ji * dJ * Ji)))
    Yr = realify(Ji)
    D = dict(k=K, n=N, pc=pc, h=h, F=m.ROWS,
             cR=[nint(mp.re(xc[j])) for j in range(N)], cI=[nint(mp.im(xc[j])) for j in range(N)],
             V=[[nint(mp.re(dx[j, t])) for t in range(K)] for j in range(N)] + [[nint(mp.im(dx[j, t])) for t in range(K)] for j in range(N)],
             Y=[[nint(Yr[a, c]) for c in range(2 * N)] for a in range(2 * N)],
             Y1=[[[nint(dY[t][a, c]) for c in range(2 * N)] for a in range(2 * N)] for t in range(K)])
    r = [1] * (2 * N)
    for it in range(40):
        D['rR'], D['rI'] = r[:N], r[N:]
        YF, M = ET.parts(D, slopes)
        T = [YF[a] * SC + sum(M[a][b] * r[b] for b in range(2 * N)) for a in range(2 * N)]
        if all(T[a] < r[a] * SC for a in range(2 * N)):
            break
        r = [max(r[a], (1250 * T[a]) // (1000 * SC) + 1) for a in range(2 * N)]
    else:
        raise SystemExit('the test does not pass')
    v = pc + h + D['cR'] + D['cI']
    for a in range(2 * N):
        v += D['V'][a]
    v += D['rR'] + D['rI']
    for a in range(2 * N):
        v += D['Y'][a]
    for t in range(K):
        for a in range(2 * N):
            v += D['Y1'][t][a]
    return v


def parts_of(box, step, kind, done):
    """the halvings of a box: lam into two halves (at most 4 times, then p1 and p2 into four quarters; kind COLL: the quarters first, twice, then lam)"""
    first = 2 if kind == 'COLL' else 4
    if (done < first) == (kind == 'COLL'):
        (a0, a1), (c0, c1) = box[1], box[2]
        am, cm = (a0 + a1) / 2, (c0 + c1) / 2
        return [(box[0], pa, pc) for pa in ((a0, am), (am, a1)) for pc in ((c0, cm), (cm, c1))][step]
    lo, hi = box[0]
    mid = (lo + hi) / 2
    return [((lo, mid), box[1], box[2]), ((mid, hi), box[1], box[2])][step]


def text(name, items, cells):
    ch = name.split('_k0_')[0]
    kind = [k for k in KINDS if ch.endswith(k)][0]
    m, slopes = chart(ch)
    vs = []
    for it in items:
        c, path = it.split(':')
        box, start = cells[(ch, int(c))]
        for done, step in enumerate('' if path == '-' else path):
            x = newton(m, middle(box), start)
            start = [complex(float(mp.re(z)), float(mp.im(z))) for z in x]
            box = parts_of(box, int(step), kind, done)
        vs.append(certificate(m, slopes, box, start))
    mx = max(abs(x) for v in vs for x in v)
    W = ((mx.bit_length() + 2 + 7) // 8) * 8
    OFF = 1 << (W - 1)
    Ps = []
    for v in vs:
        P = 0
        for j, x in enumerate(v):
            P |= (x + OFF) << (W * j)
        Ps.append(P)
    ns = 'EQCZ.CCert.' + name
    c0, c1 = items[0].split(':')[0], items[-1].split(':')[0]
    L = ['import EQCZ.CornerTreesV4', 'import EQCZ.CornerPackNV1', '',
         'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
         '/-! # %s (p3dcZeta1, generated by py/corner_emit_v2.py): %d packed inner-corner kcheckT certificates of chart' % (ns, len(vs)),
         'EQCZ.CT4.F_%s, lam cell 0 (eqMassCorner1 v4 module cells %s..%s; index in %s.tsv). Each `C i` is checked by' % (ch, c0, c1, name),
         '`decide +kernel`; consumers apply TM2GK `KDataT.kcheckT_exists_unique` to `C i` and `ok<i>`. -/', '',
         'namespace ' + ns, '', 'open HA1.GK HA1.GK.TM2 EQCZ.CP', '',
         'noncomputable def Ps : List Nat := [' + ', '.join(hex(x) for x in Ps) + ']', '',
         'noncomputable def C (i : Nat) : KDataT := ofPkN 3 7 EQCZ.CT4.F_%s %d (Ps.getD i 0)' % (ch, W), '']
    L += ['theorem ok%d : (C %d).kcheckT = true := by decide +kernel' % (i, i) for i in range(len(vs))]
    return '\n'.join(L + ['', 'end ' + ns, '', '#print axioms %s.ok0' % ns, ''])


def job(a):
    name, items, cells, out = a
    mp.mp.dps = 34
    t = text(name, items, cells)
    f = os.path.join(out, 'EQCZ', 'CCert', name + '.lean')
    part = '%s.part%d' % (f, os.getpid())
    with open(part, 'w', encoding='utf-8') as g:
        g.write(t)
    os.replace(part, f)
    return name


def main():
    data, what, out = sys.argv[1], sys.argv[2], sys.argv[3]
    names = [what]
    if what.startswith('@'):
        with open(what[1:], encoding='utf-8') as f:
            names = [l.split()[0] for l in f if l.strip()]
    os.makedirs(os.path.join(out, 'EQCZ', 'CCert'), exist_ok=True)
    want = {n.split('.')[-1] for n in names if n.startswith('EQCZ.CCert.')}
    want = {n for n in want if not os.path.exists(os.path.join(out, 'EQCZ', 'CCert', n + '.lean'))}
    mods = {}
    with open(os.path.join(data, 'modules.tsv'), encoding='utf-8') as f:
        for l in f:
            n, _, r = l.rstrip('\n').partition('\t')
            if n in want:
                mods[n] = r.split(' ')
    if want - set(mods):
        raise SystemExit('no module of this folder: ' + ' '.join(sorted(want - set(mods))[:5]))
    if not mods:
        return
    need = {(n.split('_k0_')[0], int(x.split(':')[0])) for n, r in mods.items() for x in r}
    cells = {}
    with lzma.open(os.path.join(data, 'cells.tsv.xz'), 'rt') as f:
        for l in f:
            c, i, b, s = l.rstrip('\n').split('\t')
            if (c, int(i)) in need:
                b, s = [float(x) for x in b.split()], [float(x) for x in s.split()]
                cells[(c, int(i))] = (tuple(zip(b[::2], b[1::2])), [complex(x, y) for x, y in zip(s[::2], s[1::2])])
    jobs = []
    for n in sorted(mods):
        ch = n.split('_k0_')[0]
        jobs.append((n, mods[n], {(ch, int(x.split(':')[0])): cells[(ch, int(x.split(':')[0]))] for x in mods[n]}, out))
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or (os.cpu_count() or 1))
    if lanes == 1:
        for j in jobs:
            job(j)
    else:
        from multiprocessing import Pool
        with Pool(lanes) as p:
            for _ in p.imap_unordered(job, jobs, chunksize=1):
                pass


if __name__ == '__main__':
    main()
