#!/usr/bin/env python3
"""leaf.py ROWS OUT LEFT        (called by make.sh, which sets the arithmetic of the matrix library before python starts)
ROWS = lines of data/leaves.tsv: module TAB arithmetic TAB first 16 digits of the SHA-256 of the text TAB cells (JSON).  Writes OUT/<path of the module>.lean for every line whose text has the right sum; the other lines go into LEFT.
SAME_BYTES=0: every text is written, whatever its sum.  JOBS = number of processes (default 1).
A cell = [name, equations, letter, centre c, half widths h, setting, start zero, smallest radii or null]:
  h has three numbers (a box) or six (a slanted box:  t = c0 + h0 q0,  x = c1 + h3 q0 + h1 q1,  e = c2 + h4 q0 + h5 q1 + h2 q2,  |q| <= 1);
  setting = [degree of the centre, degree of the approximate inverse, two degrees of the exact test];
  start zero = 22 numbers, real and imaginary part of the eleven unknowns at the centre."""
import hashlib, json, os, sys
os.environ.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import pk2fast_v3 as F
import pkl_emit_v2 as E
import linear

EQ = dict(y='y', q='q', p='p', M0='m', M1='m')
CHART = dict(y='PK2.ChartEsc13V4y', q='PK2.ChartEsc23V4q', p='PK2.ChartEsc23V4p', m='EJ1ESC.ChartEsc23V4m')
Q40 = 1 << 40
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


class Cells(F.Kernel):
    """one zero over a box or a slanted box: Taylor coefficients of the centre and of the approximate inverse from its values at points with |u1| = |u2| = |u3| = 1 (Cauchy), then the exact test in whole numbers"""

    def __init__(s, rows, DC, DY, LR, LM, kind):
        pinv = np.linalg.pinv; np.linalg.pinv = lambda a: np.zeros((a.shape[1], a.shape[0]))        # the fit at real points, which the base class prepares, is not used here
        try: super().__init__(rows, DC, DY, LR, LM)
        finally: np.linalg.pinv = pinv
        n = DC + 4; w = np.exp(2j * np.pi * np.arange(n) / n); s.U = np.array([[a, b, c] for a in w for b in w for c in w])
        mon = lambda ms: np.array([s.U[:, 0] ** m[0] * s.U[:, 1] ** m[1] * s.U[:, 2] ** m[2] for m in ms])
        s.PC, s.PY = mon(s.msC).conj() / len(s.U), mon(s.msY).conj() / len(s.U)
        s.Q = np.array([[u[0] ** m[0] * u[1] ** m[1] * u[2] ** m[2] for m in F.G.monos3(2)] for u in s.U])
        s.lin = linear.Linear(kind); s.equations = linear.program(s); s.P27 = FIT['P27', kind]

    def newton(s, X, Pm, its=30, tol=1e-15): return linear.newton(s.equations, s.lin, X, Pm, its, tol)

    def follow(s, at, x0, steps):
        """the zero at all points at(U): first at 27 real points in small steps, then from the quadratic polynomial through them"""
        for n in steps:
            Z = np.tile(x0, (27, 1)); bad = False
            for k in range(1, n + 1):
                Zn, r, _ = s.newton(Z, at(s.U27, k, n), 12, 1e-12)
                if not np.all(np.isfinite(Zn)) or np.max(r) > 1e-6: bad = True; break
                Z = Zn
            if bad: continue
            Z0 = s.lin.mul(s.Q, s.lin.mul(s.P27, Z)); A = s.newton(Z0, at(s.U, 1, 1), 14, 1e-14)
            if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
            e, m = np.max(np.abs(A[0] - Z0)), np.max(np.abs(Z0 - x0))
            if n == steps[-1] or e <= .1 * m + 1e-9: return A
        return None

    def box(s, c, h, x0):
        p0, H = np.array(c, float), np.array(h, float); x0, _, _ = s.newton(x0[None], p0[None], 30, 1e-14); x0, r0 = s.zero(p0, x0[0])
        if not r0 < 1e-9: return None
        nd = s.follow(lambda U, k, n: p0 + H * U if n == 1 else p0 + H * (k / n) * U, x0, (2, 8))
        q = [F.G.dy_poly({(0, 0, 0): complex(p0[b]), E3[b]: complex(H[b])}) for b in range(3)]
        return s.prove(nd, q, [sorted(q[b][0].items()) for b in range(3)], None)

    def slanted(s, c, h, x0, least):
        """all numbers of c and h are multiples of 2^-40"""
        c = np.array(c, float); m = np.array([[h[0], 0, 0], [h[3], h[1], 0], [h[4], h[5], h[2]]], float); x0, r0 = s.zero(c, x0); T = m.T.copy()
        if not r0 < 1e-9: return None
        nd = s.follow(lambda U, k, n: c + s.lin.mul(U, T) if n == 1 else c + s.lin.real(U * (k / n), T), x0, (2, 8, 24))
        ex = lambda v: int(round(v * Q40)) << 24
        q = [[((0, 0, 0), ex(c[0])), (E3[0], ex(h[0]))], [((0, 0, 0), ex(c[1])), (E3[1], ex(h[1])), (E3[0], ex(h[3]))], [((0, 0, 0), ex(c[2])), (E3[2], ex(h[2])), (E3[1], ex(h[5])), (E3[0], ex(h[4]))]]
        for b in range(3):
            for t, v in q[b]: assert abs(v / 2. ** 64 - (c[b] if t == (0, 0, 0) else m[b, E3.index(t)])) == 0., 'not on the grid 2^-40'
        return s.prove(nd, [(dict(v), {}) for v in q], q, least)

    def prove(s, nd, param, pcs, least, facs=(1.3, 1.7, 1.15, 2.2), its=8):
        """polynomials from the values at the points, rounded to multiples of 2^-64, and radii for which the exact test says yes"""
        G, SD, N, lin = F.G, F.SD, s.N, s.lin
        if nd is None: return None
        Z, _, J = nd; Ys = lin.inverse(J); sc = lin.mul(s.PC, Z); sy = lin.mul(s.PY, Ys.reshape(len(Z), N * N))
        cen = [G.dy_poly({k: sc[i, l] for i, k in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({k: sy[i, a * N + j] for i, k in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        d = s.pack(cen, Yd, param); A = s.normA(d)
        if A is None: return None
        Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None
        if least is not None: Af = np.maximum(Af, np.array(least, float))
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for _ in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: break
                ok, w, rin = s.test(A, B, radN); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = (w, ok, radN, rin)
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break                       # a question yes or no: no digit of a library enters the text
                rad = f * lin.solve(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None or not best[1]: return None
        _, _, radN, rin = best; st = lambda dp, ts: [F.XT.enc_stream(96, ts, dp[0]), F.XT.enc_stream(96, ts, dp[1])]
        return dict(N=N, DC=s.DC, DY=s.DY, LR=s.LR, LM=s.LM, wd=96, radN=radN, rinN=rin, body=s.body, outB=s.outB, pcs=[[[list(t), int(v)] for t, v in p] for p in pcs], par_st=[[] for _ in range(N)], lam_st=[],
                    cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)])


def fit(f):
    """data/fit.txt: the matrix of the quadratic fit at 27 points as each kind of processor computed it: name, kind, rows, columns, numbers (hexadecimal doubles)"""
    M = {}
    for l in open(f):
        t = l.split()
        if t and t[0][0] != '#': M[t[0], int(t[1])] = np.frombuffer(bytes.fromhex(t[4]), '<f8').reshape(int(t[2]), int(t[3])).copy()
    return M


FIT = fit(os.path.join(HERE, '..', 'data', 'fit.txt'))
KC = {}


def kernel(form, setting, kind):
    k = form, tuple(setting), kind
    if k not in KC: KC[k] = Cells('%s/equations_%s.py' % (HERE, EQ[form]), *setting, kind)
    return KC[k]


def certificate(cell, kind):
    _, form, _, c, h, setting, z, least = cell; K = kernel(form, setting, kind); X = np.array([complex(z[2 * i], z[2 * i + 1]) for i in range(K.N)])
    return K.slanted(c, h, X, least) if len(h) == 6 else K.box(c, h, X)


def text(module, cells, kind):
    f = EQ[cells[0][1]]; c = 'PEGC.ChO' + f
    head = '/-! # %s (pocketEnd1, gc_pack_v5.py): light certificates of the ONE-ZERO cells (chart %s)' % (module, CHART[f])
    for i, q in enumerate(cells): head += '\n* C%d: %s form %s kq %s c %s h %s set %s' % (i, q[0], q[1], q[2], q[3], q[4], q[5])
    L = ['import PKL.CertF', 'import ' + c, 'import %sJ' % c, ''] + E.HD + [head + ' -/', '', 'namespace ' + module, 'open MixTM5 MixTMKitsW192', '']
    for i, q in enumerate(cells):
        r = certificate(q, kind)
        if r is None: return None
        L += E.cert_lean(r, i, 'PEGC', c)
    return '\n'.join(L + ['end ' + module]) + '\n'


def one(line):
    module, kind, want, cells = line.rstrip('\n').split('\t'); t = text(module, json.loads(cells), int(kind)); s = hashlib.sha256(t.encode()).hexdigest() if t else ''
    if t and (s[:16] == want or os.environ.get('SAME_BYTES', '1') == '0'):
        p = '%s/%s.lean' % (sys.argv[2], module.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part%d' % os.getpid(), 'w').write(t); os.replace(p + '.part%d' % os.getpid(), p); return None
    return line


if __name__ == '__main__':
    rows = open(sys.argv[1]).readlines(); J = min(int(os.environ.get('JOBS', '1')), max(1, len(rows)))
    if J == 1: left = [one(l) for l in rows]
    else:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(J) as p: left = list(p.imap_unordered(one, rows))
    open(sys.argv[3], 'w').writelines(l for l in left if l)
