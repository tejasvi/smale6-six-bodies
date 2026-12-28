""
import sys, math
A = '@KIT@/kb/src/'; ARG0 = sys.argv[:]; sys.path[:0] = [A + 's31/creg/py', A + 's07/py']; sys.argv = ['x', 'dbg0']
import sz_exact_v1 as SZ, numpy as np
from fractions import Fraction as Fr
sys.argv = ARG0; G, X, T, KC, GR, TW, KG3, C, EL, EM, LW = SZ.G, SZ.X, SZ.T, SZ.KC, SZ.GR, SZ.TW, SZ.KG3, SZ.C, SZ.EL, SZ.EM, SZ.LW; SC = SZ.SC; V = lambda i: ['var', i]; ONE = ['cst', SC, 0]; THREE = ['cst', 3 * SC, 0]; mul = lambda a, b: ['mul', a, b]; add = lambda a, b: ['add', a, b]; sub_ = lambda a, b: ['sub', a, b]; P = SZ.IX
import dz_prog_v9 as P4, dz_prog_v7 as D7, dz_canon_v1 as DC
P4.C0, P4.BASE, P4.UB, P4.IV = D7.C0, D7.BASE, DC.UB, DC.IV
NT = 16; TN = 'sg1 sigma iX1 y q A3 A4 B1 w B2 B3 ip P0 P1 P2 P3'.split(); LAB = [(j, sg) for j in (0, 1, 2) for sg in (1, -1)]
class Prog:
    """program of one mode with everything the tree needs"""
    def __init__(s, sgn, mode, ks): s.mode = mode; s.st, s.P = P4.steps(sgn, mode, ks); s.ix = s.P.ix; s.N0 = 35 + len(s.P.sl); s.OM, s.M5, s.OP, s.X2R = (s.ix[n] for n in ('Om_0', 'M5', 'op', 'X2r')); s.UE = sorted({s.ix[P4.UB[mode[0]]], s.ix[P4.IV[mode[1]] or P4.UB[mode[0]]]}); s.RWS = [(j, sg, dict(d, Om=s.ix['Om_%d' % j], FS=s.ix['FS_%d' % j])) for j, sg, d in P4.rows(s.P)]; s.NM = {i: n for n, i in s.ix.items()}
    def name(s, sl): return s.NM.get(sl) or ('%s(%d,%+d)' % (TN[(sl - s.N0) % NT], *LAB[(sl - s.N0) // NT]) if sl is not None and sl >= s.N0 else str(sl))
_pc = {}
def prog(sgn, mode, ks):
    if (sgn, mode, ks) not in _pc: _pc[(sgn, mode, ks)] = Prog(sgn, mode, ks)
    return _pc[(sgn, mode, ks)]
dyc = lambda x: int(round(x * 2 ** 80 / 2 ** 40)) * 2 ** 40
def tail(pg, n, j, d, co, pv):
    M5, OP, OM = pg.M5, pg.OP, pg.OM
    s = lambda i: V(n + i); c = [['cst', dyc(x), 0] for x in co]
    if pv == -2:
        x, y, o, c3 = V(d['X1']), V(d['X2']), V(OM), ['cst', 3 * SC, 0]; ix = pg.ix; W = lambda q: V(ix[q])
        st = [mul(mul(y, y), y), mul(mul(x, x), x), mul(s(0), V(M5)), mul(s(1), mul(mul(o, o), o)) if j == 0 else s(1),                                              # 0 X2^3, 1 X1^3, 2 Q, 3 X
              mul(c3, mul(mul(mul(W('m5h'), V(d['FS'])), W('HT')), mul(mul(o, o), s(1)) if j == 0 else s(1))),                                                       # 4 D0
              mul(W('ell'), mul(x, mul(y, y))), mul(s(5), V(d['H0'])), mul(s(5), V(d['H1'])), mul(W('ell'), W('em')),                                                # 5 ell X1 X2^2, 6 D1, 7 D2, 8 (ell m5h)^2
              mul(s(8), mul(V(d['Gp']) if j == 0 else mul(V(d['Om']), V(d['Gp'])), s(0)))] + [['cst', 0, 0]] * 6                                                     # 9 D4
        return [dict(kind='ce', slot=n + i, x=q) for i, q in enumerate(st)]
    st = [dict(kind='ce', x=add(add(add(c[0], mul(c[1], V(0))), mul(c[2], V(1))), mul(c[3], V(2)))), dict(kind='ce', x=mul(s(0), V(OM)) if j == 0 else s(0)), dict(kind='rcp', x=d['X1']), dict(kind='ce', x=mul(mul(V(d['X2']), s(2)), s(0))), dict(kind='ce', x=mul(mul(mul(s(3), s(3)), s(3)), V(M5))), dict(kind='ce', x=mul(s(4), V(d['a3']))), dict(kind='ce', x=mul(mul(s(4), V(OP)), s(1)))]
    if pv < 0: st += [dict(kind='ce', x=['cst', 0, 0])] * 9
    else: st += [dict(kind='ce', x=mul(V(d['H1']), s(1))), dict(kind='ce', x=mul(s(3), s(1))), dict(kind='ce', x=mul(s(8), V(d['K1']))), dict(kind='ce', x=mul(mul(s(8), s(1)), V(d['K2']))), dict(kind='rcp', x=[d['H0'], n + 7, n + 9, n + 10][pv])] + [dict(kind='ce', x=mul(V(q), s(11))) for q in (d['H0'], n + 7, n + 9, n + 10)]
    return [dict(x, slot=n + i) for i, x in enumerate(st)]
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
    """largest b with one polynomial and direction positive on [a, b]"""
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
