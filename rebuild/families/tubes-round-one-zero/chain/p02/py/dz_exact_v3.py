import sys, math
A = '@ROOT@/'; ARG0 = sys.argv[:]; sys.path[:0] = [A + 'p23/creg/py', A + 'p08/py']; sys.argv = ['x', 'dbg0']
import sz_exact_v1 as SZ, numpy as np
from fractions import Fraction as Fr
sys.argv = ARG0; G, X, T, KC, GR, TW, KG3, C, EL, EM, LW = SZ.G, SZ.X, SZ.T, SZ.KC, SZ.GR, SZ.TW, SZ.KG3, SZ.C, SZ.EL, SZ.EM, SZ.LW; SC = SZ.SC; V = lambda i: ['var', i]; ONE = ['cst', SC, 0]; THREE = ['cst', 3 * SC, 0]; mul = lambda a, b: ['mul', a, b]; add = lambda a, b: ['add', a, b]; sub_ = lambda a, b: ['sub', a, b]; P = SZ.IX
L0NAMES = ['Om_0', 'FS_0', 'al2_0', 'a3_0', 'D_0', 'bs_0', 'Omm_0', 'hh_0', 'H0_0', 'H1_0', 'mf_0', 'K1_0', 'X2_0', 'Oq_0p', 'G3_0p', 'X1_0p', 'K2_0p', 'Oq_0m', 'G3_0m', 'X1_0m', 'K2_0m']
def lab0():
    r, k, PP, m5Y, Yb, QK, kh, kh2, Lz, op, N3, m5, m52, PU, FY5, Nk, Pc, Mc = (V(P[n]) for n in ('r', 'k', 'PP', 'm5Y', 'Yb', 'QK', 'kh', 'kh2', 'Lzk', 'op', 'N3', 'm5', 'm52', 'PU', 'FY5', 'Nk', 'P3c', 'M3c')); s = lambda i: V(224 + i)
    e = [sub_(ONE, mul(r, r)), sub_(Pc, mul(mul(r, k), Mc)), mul(V(9), V(9)), mul(s(2), V(9)), mul(Nk, s(2)), add(mul(mul(s(0), Yb), QK), sub_(mul(mul(mul(THREE, s(0)), Lz), kh), mul(mul(mul(THREE, op), s(1)), kh2))), mul(mul(s(0), m5), N3), mul(mul(THREE, s(2)), kh2), mul(s(7), PU), mul(s(7), FY5),
         mul(mul(mul(THREE, m52), s(1)), s(3)), mul(s(10), kh2), mul(s(4), m5)]
    for sg, i in ((1, 13), (-1, 17)): o = sub_ if sg == 1 else add; e += [o(PP, mul(s(3), m5Y)), add(mul(s(6), o(ONE, s(3))), s(5)), mul(s(i), kh), mul(m52, s(i + 1))]
    return [dict(slot=224 + i, kind='ce', x=x) for i, x in enumerate(e)]
L0 = lab0(); assert len(L0) == 21; N0 = 245; NT = 16; OM = 224; NAMES = {}
for n_, i_ in P.items(): NAMES.setdefault(i_, n_)
for i_, n_ in enumerate(L0NAMES): NAMES[224 + i_] = n_
TN = 'sg1 sigma iX1 y q A3 A4 B1 w B2 B3 ip P0 P1 P2 P3'.split()
RWS = [(0, 1, dict(X1=239, X2=236, K2=240, K1=235, H0=232, H1=233, a3=227)), (0, -1, dict(X1=243, X2=236, K2=244, K1=235, H0=232, H1=233, a3=227))] + [(j, sg, {n: d[n][0] for n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3')}) for j, sg, d in SZ.LR]; M5, OP = P['m5'], P['op']
dyc = lambda x: int(round(x * 2 ** 80 / 2 ** 40)) * 2 ** 40
def tail(n, j, d, co, pv):
    s = lambda i: V(n + i); c = [['cst', dyc(x), 0] for x in co]
    st = [dict(kind='ce', x=add(add(add(c[0], mul(c[1], V(0))), mul(c[2], V(1))), mul(c[3], V(2)))), dict(kind='ce', x=mul(s(0), V(OM)) if j == 0 else s(0)), dict(kind='rcp', x=d['X1']), dict(kind='ce', x=mul(mul(V(d['X2']), s(2)), s(0))), dict(kind='ce', x=mul(mul(mul(s(3), s(3)), s(3)), V(M5))), dict(kind='ce', x=mul(s(4), V(d['a3']))), dict(kind='ce', x=mul(mul(s(4), V(OP)), s(1)))]
    if pv < 0: st += [dict(kind='ce', x=['cst', 0, 0])] * 9
    else: st += [dict(kind='ce', x=mul(V(d['H1']), s(1))), dict(kind='ce', x=mul(s(3), s(1))), dict(kind='ce', x=mul(s(8), V(d['K1']))), dict(kind='ce', x=mul(mul(s(8), s(1)), V(d['K2']))), dict(kind='rcp', x=[d['H0'], n + 7, n + 9, n + 10][pv])] + [dict(kind='ce', x=mul(V(q), s(11))) for q in (d['H0'], n + 7, n + 9, n + 10)]
    return [dict(x, slot=n + i) for i, x in enumerate(st)]
def name(sl): return NAMES.get(sl) or ('%s(%d,%+d)' % (TN[(sl - N0) % NT], RWS[(sl - N0) // NT][0], RWS[(sl - N0) // NT][1]) if sl is not None and sl >= N0 else str(sl))
ND = 64; VT = [(Fr(round(1024 * math.cos(2 * math.pi * k / ND)), 1024), Fr(round(1024 * math.sin(2 * math.pi * k / ND)), 1024)) for k in range(ND)]; Z4 = (Fr(0),) * 4; MONE = (Fr(-1), Fr(-1), Fr(0), Fr(0))
def reLo(v, b): return min(v[0] * b[0], v[0] * b[1]) - max(v[1] * b[2], v[1] * b[3])
def seg(l, a, b): return sum(c * ((a if c >= 0 else b) ** k) for k, c in enumerate(l)) > 0
def tl(l, T_):
    h = l[4]
    if h < 0: return False
    for c in (l[3], l[2], l[1]):
        h = h * T_ + c
        if h < 0: return False
    return h * T_ + l[0] > 0
VF = np.array([[float(a), float(b)] for a, b in VT]); pw = lambda t: np.array([t ** k for k in range(5)])
def lowF(Pl):
    out = np.zeros((5, ND))
    for k, b in enumerate(Pl): rl, rh, il, ih = (float(x) for x in b); out[k] = np.minimum(VF[:, 0] * rl, VF[:, 0] * rh) - np.maximum(VF[:, 1] * il, VF[:, 1] * ih)
    return out
def reach(L, a, tol=0.):
    best = (a, 0, 0)
    for i, l in enumerate(L):
        val = lambda b: (np.where(l >= 0, l * pw(a)[:, None], l * pw(b)[:, None])).sum(0) - tol; x, y = (a or 1e-9), max(a * 1e4, 1e7)
        if (val(x * (1 + 1e-6)) <= 0).all(): continue
        for _ in range(42):
            m = math.sqrt(x * y)
            if (val(m) > 0).any(): x = m
            else: y = m
        if x > best[0]: best = (x, i, int(np.argmax(val(x))))
    return best
def tails(L, a):
    for i, l in enumerate(L):
        h = l[4].copy(); ok = h >= 0
        for c in (l[3], l[2], l[1]): h = h * a + c; ok &= h >= 0
        ok &= h * a + l[0] > 1e-9
        for k in np.nonzero(ok)[0][:2]: yield i, int(k)
def cover(PL, nmax=40):
    L = [lowF(p) for p in PL]; a = 0.; aF = Fr(0); segs = []
    while len(segs) < nmax:
        for i, k in tails(L, a):
            if tl([reLo(VT[k], b) for b in PL[i]], aF): return segs, (i, k)
        b, i, k = reach(L, a, 1e-9)
        if b <= a * 1.004: return None, a
        done = False
        for sh in (1e-3, 1e-2, .05):
            bF = Fr(int((a + (b - a) * (1 - sh)) * 2 ** 20), 2 ** 20)
            if bF > aF and seg([reLo(VT[k], z) for z in PL[i]], aF, bF): done = True; break
        if not done: return None, a
        segs.append((bF, i, k)); a, aF = float(bF), bF
    return None, a
def fcover(L, nmax=40):
    a = 0.; n = 0
    while n < nmax:
        for _ in tails(L, a): return n + 1, a
        b = reach(L, a)[0]
        if b <= a * 1.01: return None, a
        a = b * .995; n += 1
    return None, a
