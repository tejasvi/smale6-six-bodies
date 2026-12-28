#!/usr/bin/env python3
"""As hsub_gen_v7.py, for tubes of degree 4, 6 and 8: the program starts itself again with the degree of the record."""
import sys
import os
import json
import re
import math
import cmath
from fractions import Fraction as Fr

SC = 60
K = 60
DEG = int(os.environ.get('HSUB_DEG', '8'))   # set by restart_with_degree from the record's layout
DD = 2 * DEG + 1
SBITS = 184


def kept_idx(Dd, k, b, Dp):
    if k == 0:
        return [0]
    out = []
    for a in range(b + 1):
        for j in kept_idx(Dd, k - 1, b - a, Dp * Dd):
            out.append(j + a * Dp)
    return out


KEPT = kept_idx(DD, 3, DEG, 1)


def rec_degree(R):
    """Taylor degree of a record: from its field 'layout'; an old slim file without that field is accepted only if its number of coefficients
    proves degree 8 (more than the 84 that degree 6 can have)."""
    lay = R.get('layout')
    if lay is not None:
        if lay not in ('LAY_n3d4s184', 'LAY_n3d6s184', 'LAY_n3d8s184'):
            sys.exit('unknown layout %r' % lay)
        return int(lay[7])
    uts = [v['utube'] for v in R['roots'].values() if v.get('utube')] if 'roots' in R else [R['utube']]
    c = max(natr_dec(int(x, 16) >> 7)[0] for u in uts for p in u['cen'] for x in p[:2])
    if c > 84:
        return 8
    sys.exit('record without a layout field and with only %d coefficients: degree unknown, make the slim file again with slim_local_lay_v1.py' % c)


def restart_with_degree(R):
    """the module constants depend on the degree, so the program starts itself again with the record's degree in HSUB_DEG"""
    d = rec_degree(R)
    if d != DEG:
        if os.environ.get('HSUB_DEG') is not None:
            sys.exit('degree %d after a restart with %d' % (d, DEG))
        os.environ['HSUB_DEG'] = str(d)
        sys.stdout.flush()
        os.execv(sys.executable, sys.orig_argv)


def natr_dec(x):
    L = x % 128
    y = x >> 7
    return y % (1 << L), y >> L


def dec_comp(x):
    w = x % 128
    c, rest = natr_dec(x >> 7)
    js = KEPT[:c]
    acc = 0
    bias = 0
    for j in js:
        acc += (rest % (1 << w)) << (SBITS * j)
        rest >>= w
        bias |= (1 << (w - 1)) << (SBITS * j)
    return acc - bias


def digits_of(x):
    """the digits of x to the base 2^SBITS between -half and half - 1, {place: digit}, zeros left out. Half a digit is added at every place, so that
    nothing is borrowed; then the number is cut in halves again and again."""
    half = 1 << (SBITS - 1)
    n = x.bit_length() // SBITS + 2
    todo = [(x + half * (((1 << SBITS * n) - 1) // ((1 << SBITS) - 1)), 0, n)]
    out = {}
    while todo:
        y, j, n = todo.pop()
        if n > 1:
            m = n // 2
            todo.append((y >> SBITS * m, j + m, n - m))
            todo.append((y & ((1 << SBITS * m) - 1), j, m))
        elif y != half:
            out[j] = y - half
    return out


def slices3(x):
    dg = digits_of(x)
    return [[[dg.get(a0 + DD * a1 + DD * DD * a2, 0) if a0 + a1 + a2 <= DEG else 0 for a2 in range(DEG + 1)]
             for a1 in range(DEG + 1)] for a0 in range(DEG + 1)]


# ------------------------------------------------------------------ list polynomials (mirror of SPSP1 / NOW1)
def addL(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def smulL(c, p):
    return [c * a for a in p]


def convL(p, q):
    if not p:
        return []
    out = [0] * (len(p) + max(len(q), 1) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def l1L(p):
    return sum(abs(a) for a in p)


def lbL(p):
    return (p[0] if p else 0) - l1L(p[1:])


def add2(P, Q):
    n = max(len(P), len(Q))
    return [addL(P[i] if i < len(P) else [], Q[i] if i < len(Q) else []) for i in range(n)]


def smul2(c, P):
    return [smulL(c, l) for l in P]


def mul2(P, r):
    out = []
    for k, rk in enumerate(r):
        out = add2(out, [[]] * k + smul2(rk, P))
    return out


def add3(P, Q):
    n = max(len(P), len(Q))
    return [add2(P[i] if i < len(P) else [], Q[i] if i < len(Q) else []) for i in range(n)]


def smul3(c, P):
    return [smul2(c, L) for L in P]


def mulx0(P, r):
    out = []
    for k, rk in enumerate(r):
        out = add3(out, [[]] * k + smul3(rk, P))
    return out


def mulx1(P, r):
    return [mul2(L, r) for L in P]


def mulx2(P, r):
    return [[convL(l, r) for l in L] for L in P]


def emb0(r):
    return [[[c]] for c in r]


def emb1(r):
    return [[[c] for c in r]]


def emb2(r):
    return [[list(r)]]


def l13(P):
    return sum(l1L(l) for L in P for l in L)


def powL(p, n):
    out = [1]
    for _ in range(n):
        out = convL(out, p)
    return out


# ------------------------------------------------------------------ approximants (float Chebyshev, rounded to 2^60)
def cheb_mono(fn, deg):
    n = deg + 1
    xs = [math.cos(math.pi * (k + 0.5) / n) for k in range(n)]
    vs = [fn(x) for x in xs]
    cs = []
    for j in range(n):
        s = 0
        for k in range(n):
            s += vs[k] * math.cos(j * math.pi * (k + 0.5) / n)
        cs.append(s * (2 if j else 1) / n)
    T = [[1.0], [0.0, 1.0]]
    for j in range(2, n):
        a = [0.0] + [2 * c for c in T[j - 1]]
        b = T[j - 2] + [0.0] * (len(a) - len(T[j - 2]))
        T.append([a[i] - b[i] for i in range(len(a))])
    mono = [0] * n
    for j in range(n):
        for i, c in enumerate(T[j]):
            mono[i] += cs[j] * c
    return mono


def rnd(x):
    return int(round(x * float(1 << K)))


def approximants(cs, hs, k, mm, dq=6, dz=8, ds=6, dr=4):
    c0, c1, c2 = [v / float(1 << SC) for v in cs]
    h0, h1, h2 = [v / float(1 << SC) for v in hs]
    kT = k + 2
    qn = [rnd(v) for v in cheb_mono(lambda b: 1 / math.sqrt(c1 + h1 * b), dq)]
    if mm:
        zz = cheb_mono(lambda b: ((c2 + h2 * b) ** kT - 1j) / ((c2 + h2 * b) ** kT + 1j), dz)
        zr = [rnd(v.real) for v in zz]
        zi = [rnd(v.imag) for v in zz]
    else:
        zr, zi = [1 << K], []
    prn = [rnd(v) for v in cheb_mono(lambda b: 1 / (1 - (c0 + h0 * b) ** 3), dr)]
    best = None
    for dgr in range(ds + 1):
        psn = [rnd(v) for v in cheb_mono(lambda b: max(c0 + h0 * b, 0.0) ** 1.5, dgr)]
        for _ in range(80):
            if lbL(psn) > 0:
                break
            psn[0] += max(1, -lbL(psn)) + (1 << (K - 30))
        if lbL(psn) <= 0:
            continue
        Rs = addL(smulL(1 << 120, powL([cs[0], hs[0]], 3)), smulL(-(1 << 180), convL(psn, psn)))
        val = Fr(l1L(Rs), 1 << 300) / Fr(lbL(psn), 1 << 60)
        if best is None or val < best[0]:
            best = (val, psn)
    return qn, zr, zi, best[1], prn


def qh_of(c1, h1):
    m2lo = (c1 - h1) / float(1 << SC)
    Qhn = int(float(1 << K) / math.sqrt(m2lo)) + 2
    while Qhn * Qhn * (c1 - h1) < (1 << 180):
        Qhn += 1
    return Qhn


# ------------------------------------------------------------------ exact mirror of NOW1.grdB / finB
def gget(L, j):
    return L[j] if j < len(L) else 0


def K0r(re, im):
    return (gget(re, 0) * (1 << 64) - (gget(re, 1) * gget(re, 4) - gget(im, 1) * gget(im, 4)) -
            (gget(re, 2) * gget(re, 5) - gget(im, 2) * gget(im, 5)) - (gget(re, 3) * gget(re, 6) - gget(im, 3) * gget(im, 6)))


def K0i(re, im):
    return (gget(im, 0) * (1 << 64) - (gget(re, 1) * gget(im, 4) + gget(im, 1) * gget(re, 4)) -
            (gget(re, 2) * gget(im, 5) + gget(im, 2) * gget(re, 5)) - (gget(re, 3) * gget(im, 6) + gget(im, 3) * gget(re, 6)))


def check(cs, hs, Sr, Si, Me, ML_ok, rad0, re, im, A, k, mm):
    qn, zr, zi, ps, pr, Qh = A
    c0, c1, c2 = cs
    h0, h1, h2 = hs
    N = 60 * k + 184
    Y = add3(mulx0(emb1([2 * c1, 2 * h1]), pr), [[[-(1 << 120)]]])
    tl = powL([c2, h2], k + 2)

    def Cpoly(r, K0):
        return add3(add3(add3([[[K0 * (1 << (60 * k + 56))]]], smul3(gget(r, 1) * (1 << (60 * k + 60)), emb0(ps))),
                         smul3(gget(r, 2) * (1 << (60 * k)), Y)), smul3(gget(r, 3), emb2(tl)))
    Dr = add3(smul3(1 << (60 * k + 4), mulx1(add3(mulx2(Sr, zr), smul3(-1, mulx2(Si, zi))), qn)), smul3(-1, Cpoly(re, K0r(re, im))))
    Di = add3(smul3(1 << (60 * k + 4), mulx1(add3(mulx2(Sr, zi), mulx2(Si, zr)), qn)), smul3(-1, Cpoly(im, K0i(re, im))))
    RQ = addL([1 << 180], smulL(-1, convL([c1, h1], convL(qn, qn))))
    if mm:
        E = 1 << (60 * (k + 2))
        RZ1 = addL(addL(convL(zr, tl), smulL(-E, zi)), smulL(-(1 << 60), tl))
        RZ2 = addL(addL(smulL(E, zr), convL(zi, tl)), [(1 << 60) * E])
        eZ = 60 + 60 * (k + 2)
    else:
        RZ1, RZ2, eZ = addL(zr, [-(1 << 60)]), zi, 60
    Rs = addL(smulL(1 << 120, powL([c0, h0], 3)), smulL(-(1 << 180), convL(ps, ps)))
    Rr = addL([1 << 240], smulL(-1, convL(pr, addL([1 << 180], smulL(-1, powL([c0, h0], 3))))))
    grd = dict(mk=ML_ok, cs3=len(cs) == 3, h0=h0 > 0, h1=h1 > 0, h2=h2 > 0, c1=h1 < c1, om=(c0 + h0) ** 3 < (1 << 180),
               sg=lbL(ps) > 0, q=lbL(qn) >= 0, Qh=(1 << 180) <= Qh * Qh * (c1 - h1))
    LD = Fr(l13(Dr) + l13(Di), 1 << N)
    FH = Fr(l13(Sr) + l13(Si), 1 << 60)
    EF = Fr(Me, 1 << 60)
    dQ = Fr(l1L(RQ), 1 << 180)
    Qhq = Fr(Qh, 1 << 60)
    dZ = Fr(l1L(RZ1) + l1L(RZ2), 1 << eZ)
    sg = Fr(lbL(ps), 1 << 60)
    dS = Fr(l1L(Rs), 1 << 300)
    dR = Fr(l1L(Rr), 1 << 240)
    om = Fr((1 << 180) - (c0 + h0) ** 3, 1 << 180)
    m2h = Fr(c1 + h1, 1 << 60)
    W1 = Fr(abs(gget(re, 1)) + abs(gget(im, 1)), 1 << 64)
    W2 = Fr(abs(gget(re, 2)) + abs(gget(im, 2)), 1 << 64)
    rU = Fr(rad0, 1 << 60)
    rho = Fr(gget(re, 11), 1 << 64)
    ok_g = all(grd.values())
    if not (sg > 0 and om > 0):
        return False, dict(grd=grd, tot=None, rho=rho)
    E = EF * Qhq + FH * Qhq * (dZ + (1 + dZ) * dQ) + W1 * (dS / sg) + W2 * (2 * m2h) * (dR / om)
    tot = LD + E + rU * Qhq
    return ok_g and tot <= rho, dict(grd=grd, tot=tot, rho=rho, LD=LD, E=E)


# ------------------------------------------------------------------ router literals and cells
def load_leaf_lits(leafdir, stem='TAIL_'):
    pat = re.compile(r'^def d_(\S+)_g([0-3]) : TubeQ := \{.*?c0re := \[([^\]]*)\], c0im := \[([^\]]*)\]')
    out = {}
    for fn in sorted(os.listdir(leafdir)):
        if not (fn.startswith(stem) and fn.endswith('.lean')):
            continue
        ns = 'PMR2.S4Leaves.' + fn[:-5]
        with open(os.path.join(leafdir, fn)) as fh:
            for line in fh:
                m = pat.match(line)
                if m:
                    out[(m.group(1), int(m.group(2)))] = dict(
                        ns=ns, name='d_%s_g%s' % (m.group(1), m.group(2)),
                        c0re=[int(v) for v in m.group(3).split(',')], c0im=[int(v) for v in m.group(4).split(',')])
    return out


UIDS = {}


def load_cells(path):
    cells = []
    with open(path) as fh:
        for line in fh:
            r = json.loads(line)
            if r.get('kind') == 'S4':
                a_, b_, n_ = r['id'].split('.')
                cells.append(dict(id=r['id'], uid=r.get('uid') or '%s_%s_%s_%s_%s' % (a_, b_, a_, b_, n_),
                                  reg=[(Fr(a), Fr(b)) for a, b in r['reg']]))
    return cells


def cells_meeting(cells, cs, hs, k):
    two = Fr(1 << SC)
    tl, th = max(Fr(cs[0] - hs[0]) / two, Fr(0)), Fr(cs[0] + hs[0]) / two
    ml, mh = Fr(cs[1] - hs[1]) / two, Fr(cs[1] + hs[1]) / two
    pl, ph = max(Fr(cs[2] - hs[2]) / two, Fr(0)), Fr(cs[2] + hs[2]) / two
    s_lo2, s_hi2 = tl ** 3, th ** 3
    y_lo, y_hi = 2 * ml / (1 - tl ** 3) - 1, 2 * mh / (1 - th ** 3) - 1
    T_lo, T_hi = pl ** (k + 2), ph ** (k + 2)
    out = []
    for cl in cells:
        (a0, b0), (a1, b1), (a2, b2) = cl['reg']
        if b0 >= 0 and b0 * b0 < s_lo2:
            continue
        if a0 > 0 and a0 * a0 > s_hi2:
            continue
        if b1 < y_lo or a1 > y_hi or b2 < T_lo or a2 > T_hi:
            continue
        out.append(cl)
    return out


def ushort(uid):
    m = re.match(r'^NP[A-Z]_(?:MM|PM|MP)_(c\d+)_NP[A-Z]_(?:MM|PM|MP)_(\d+)$', uid)
    if m:
        return '%s_%s' % m.groups()
    m = re.match(r'^NP[A-Z]_(?:MM|PM|MP)_NP[A-Z]_(?:MM|PM|MP)_(\d+)$', uid)
    if m:
        return m.group(1)
    return re.sub(r'[^A-Za-z0-9_]', '_', uid)


def lean_ints(L):
    return '[' + ', '.join(str(v) for v in L) + ']'


def main():
    mode = sys.argv[1]
    recp, leafdir, cellp = sys.argv[2:5]
    rest = sys.argv[5:]
    if mode == 'emit':
        outdir, modname = rest[:2]
        rest = rest[2:]
    roots = rest[0].split(',') if len(rest) > 0 and rest[0] != '-' else None
    k = int(rest[1]) if len(rest) > 1 else 1
    mm = int(rest[2]) if len(rest) > 2 else 1
    R = json.load(open(recp))
    restart_with_degree(R)
    cs = [int(v) for v in R['box']['cs']]
    hs = [int(v) for v in R['box']['hs']]
    lits = load_leaf_lits(leafdir)
    meet = cells_meeting(load_cells(cellp), cs, hs, k)
    print('BOX cs %s hs %s cells %s' % (cs, hs, ' '.join(cl['uid'] for cl in meet)))
    qn, zr, zi, ps, pr = approximants(cs, hs, k, mm)
    A = (qn, zr, zi, ps, pr, qh_of(cs[1], hs[1]))
    checks = []
    for rk in sorted(R['roots']):
        if roots and rk not in roots:
            continue
        ut = R['roots'][rk]['utube']
        cen = [(int(a, 16), int(b, 16)) for a, b in ut['cen']]
        rad = [int(v) for v in ut['rad']]
        Sr = slices3(dec_comp(cen[0][0]))
        Si = slices3(dec_comp(cen[0][1]))
        g = int(rk) - 1
        for cl in meet:
            cid, uid = cl['id'], cl['uid']; key = (uid, g)
            if key not in lits:
                print('MISSING', rk, cid, uid, key)
                continue
            L = lits[key]
            ok, info = check(cs, hs, Sr, Si, 0, True, rad[0], L['c0re'], L['c0im'], A, k, mm)
            print('CHECK root %s %s %s g%d %s tot/rho %s' % (rk, cid, uid, g, 'PASS' if ok else 'FAIL',
                                                         '%.4f' % float(info['tot'] / info['rho']) if info['tot'] is not None else '-'))
            checks.append(dict(root=rk, cid=cid, uid=uid, sh=ushort(uid), g=g, lit=L, ok=ok, cen=cen, rad=rad))
    if mode == 'emit':
        emit(outdir, modname, recp, cs, hs, checks, A, k, mm)


def emit(outdir, modname, recp, cs, hs, checks, A, k, mm):
    path = os.path.join(outdir, modname.split('.')[-1] + '.lean')
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    good = [c for c in checks if c['ok']]
    LAY = 'PTMCore1.LAY_n3d%ds184' % DEG
    mmL = 'true' if mm else 'false'
    s = 'import NOW1.HsubThmV1\nimport PTMCore1.LayV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n'
    s += 'set_option maxHeartbeats 0\n\n'
    s += ('/-! # %s (nearOwn1 gen/hsub_gen_v4.py): hsub checks of the near record %s (box cs %s hs %s) against the NP-G router\n'
          'leaves %s (pmReplay2 S4Leaves literals), label %s, t-power %d. One `chk` (decide +kernel) and one `hsub` (NOW1.hsub_sound)\n'
          'per check. -/\n\n') % (modname, os.path.basename(recp), cs, hs, ' '.join(sorted(set(c['uid'] for c in good))),
                                  'MM/MP' if mm else 'PM', k + 2)
    s += 'namespace %s\n\nopen NOW1\n\n' % modname
    s += 'theorem lay_ok : PTMCore1.LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += 'def BCS : List ℤ := %s\n\ndef BHS : List ℕ := %s\n\n' % (lean_ints(cs), lean_ints(hs))
    qn, zr, zi, ps, pr, Qh = A
    s += 'def A : ApxD := ⟨%s,\n  %s,\n  %s,\n  %s,\n  %s,\n  %d⟩\n\n' % (lean_ints(qn), lean_ints(zr), lean_ints(zi), lean_ints(ps),
                                                                     lean_ints(pr), Qh)
    done_roots = set()
    done_lits = set()
    for c in good:
        r = c['root']
        if r not in done_roots:
            done_roots.add(r)
            s += '/-- root %s u-tube centre streams / radius -/\ndef cenR%s : List (ℕ × ℕ) := [%s]\n\ndef radR%s : List ℕ := %s\n\n' % (
                r, r, ', '.join('(%d, %d)' % p for p in c['cen']), r, lean_ints(c['rad']))
        L = c['lit']
        tag = '%s_g%d' % (c['sh'], c['g'])
        if tag not in done_lits:
            done_lits.add(tag)
            s += '/-- %s group %d = `%s.%s` (c0re / c0im) -/\ndef re_%s : List ℤ := %s\n\ndef im_%s : List ℤ := %s\n\n' % (
                c['uid'], c['g'], L['ns'], L['name'], tag, lean_ints(L['c0re']), tag, lean_ints(L['c0im']))
        nm = 'R%s_%s' % (r, c['sh'])
        s += 'theorem chk_%s : hsubB %s BCS BHS cenR%s radR%s re_%s im_%s A %d %s = true := by decide +kernel\n\n' % (
            nm, LAY, r, r, tag, tag, k, mmL)
        s += ('theorem hsub_%s (RU : PTMCore1.TubeC) (hcen : RU.cen = cenR%s) (hrad : RU.rad = radR%s) (P : ℕ → ℝ) (q : ℂ × ℂ)\n'
              '    (hP : SPSP1.D3PTM.InBoxN BCS BHS P)\n'
              '    (hq : SPSP1.D3PTM.memUDN (fun P => SPSP1.D3PTM.cenAt BCS BHS (PTMCore1.cenOf %s (PTMCore1.decTube %s RU).cen) P 0)\n'
              '      (fun _ => SPSP1.D3PTM.radAt (PTMCore1.decTube %s RU).rad 0) P q) :\n'
              '    GSL re_%s im_%s (lamB %s (xN0 P) (xN1 P) (xN2 %d P)) (xN0 P) (xN1 P) (xN2 %d P) q :=\n'
              '  hsub_sound lay_ok rfl rfl chk_%s RU hcen hrad P q hP hq\n\n') % (
            nm, r, r, LAY, LAY, LAY, tag, tag, mmL, k, k, nm)
    s += 'end %s\n\n' % modname
    for c in good:
        s += '#print axioms %s.hsub_R%s_%s\n' % (modname, c['root'], c['sh'])
    with open(path, 'x') as f:
        f.write(s)
    for c in checks:
        print('EMIT\t%s\t%s\t%s\t%s\t%s\t%s' % (modname, c['root'], c['cid'], c['uid'], 'OK' if c['ok'] else 'FAIL_NOT_EMITTED', path))


if __name__ == '__main__':
    main()
