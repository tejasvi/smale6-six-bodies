#!/usr/bin/env python3
""
import sys, os, math, json
from fractions import Fraction as Fr
import numpy as np
_a = list(sys.argv); sys.argv = [_a[0]]; sys.path[:0] = ['@KIT@/kb/src/s19/k1h6/py']
import dzleaf_v2 as DL
sys.argv = _a
D = DL.D; Z, G, T, SZ, EL, CV, EM, LW, KG3, K0_ = D.Z, D.G, D.T, D.SZ, D.EL, D.CV, D.EM, D.LW, D.KG3, D.K; SC = Z.SC; V, mul, add, sub_ = Z.V, Z.mul, Z.add, Z.sub_; ONE, THREE = Z.ONE, Z.THREE
OFS = {(0, 1): 182, (0, -1): 186, (1, 1): 200, (1, -1): 204, (2, 1): 218, (2, -1): 222}; AL2 = {0: 174, 1: 192, 2: 210}; TH, H_, ELL, M5H, NK, PU, FY5, M5, OP = 103, 119, 74, 154, 166, 165, 163, 168, 35; NT = 18; ZERO = ['cst', 0, 0]
VT = [(int(a), int(b)) for a, b in CV.VT]; VX = np.array(VT, float); ND = len(VT); NEG = ['cst', -SC, 0]
def etail(j, sg, d, n, pv, c0):
    s = lambda i: V(n + i); of, al2 = V(OFS[(j, sg)]), V(AL2[j]); na = mul(V(NK), al2); kp = mul(THREE, mul(mul(V(TH), mul(V(ELL), V(M5H))), mul(mul(na, na), al2))); X2 = V(d['X2']); q3 = mul(mul(mul(X2, X2), X2), V(M5)); S0 = lambda f2: mul(THREE, mul(mul(V(TH), f2), mul(V(d['FS']), mul(V(H_), V(H_)))))
    if j == 0:
        w = mul(s(0), V(H_)); st = [mul(of, V(172)), mul(s(0), s(0)), ('rcp', OP), mul(['cst', c0 * SC, 0], mul(V(d['a3']), s(2))), kp, mul(mul(s(1), mul(V(172), V(d['Gp']))), s(2)), S0(s(1)), mul(mul(s(4), V(PU)), s(3)), mul(mul(s(4), V(FY5)), mul(s(3), s(3))), mul(mul(w, w), w), mul(q3, mul(mul(mul(s(3), s(3)), s(3)), mul(s(3), V(OP)))), ONE if pv == 6 else ('rcp', n + pv - 2)] + [mul(s(i), s(11)) for i in (5, 6, 7, 8)] + [mul(mul(s(10), s(2)), mul(V(172), V(d['Gp']))), mul(s(0), V(H_))]
    else:
        w = mul(of, V(H_)); A = V(d['a3']) if sg == 1 else mul(NEG, V(d['a3'])); st = [mul(of, of), A, kp, mul(s(0), mul(V(d['Om']), V(d['Gp']))), S0(s(0)), mul(s(2), V(PU)), mul(s(2), V(FY5)), mul(mul(w, w), w), q3, mul(s(8), s(1)), mul(s(8), V(OP)), ONE if pv == 6 else ('rcp', n + pv - 4),
              mul(mul(s(1), s(4)), s(11)), mul(sub_(s(3), add(mul(V(OP), s(4)), mul(s(1), s(5)))), s(11)), mul(add(mul(V(OP), s(5)), mul(s(1), s(6))), s(11)), mul(mul(V(OP), s(6)), s(11)), mul(s(8), mul(V(d['Om']), V(d['Gp']))), mul(of, V(H_))]
    assert len(st) == NT; return [dict(kind='rcp', slot=n + i, x=q[1]) if isinstance(q, tuple) else dict(kind='ce', slot=n + i, x=q) for i, q in enumerate(st)]
def _safe(cls):
    ""
    if getattr(cls, '_safe6', False): return
    f = cls.name
    def name(q, sl):
        try: return f(q, sl)
        except IndexError: return 'slot %s' % sl
    cls.name = name; cls._safe6 = True
def need(j, n, fs): return [TH, fs, H_] + ([n + 3, n + 6, n + 7, n + 8, n + 9, n + 10, n + 11] if j == 0 else [n + 4, n + 5, n + 6, n + 7, n + 9, n + 10, n + 11]) + [n + 12, n + 13, n + 14, n + 15, n + 16, n + 17]
def imul(a, b, c, d): q = (a * c, a * d, b * c, b * d); return min(q), max(q)
def rmul(A, B):
    """product of two rectangles, word for word CB.mul"""
    p, q, r, t = imul(A[0], A[1], B[0], B[1]), imul(A[2], A[3], B[2], B[3]), imul(A[0], A[1], B[2], B[3]), imul(A[2], A[3], B[0], B[1]); return (p[0] - q[1], p[1] - q[0], r[0] + t[0], r[1] + t[1])
relo = lambda v, b: min(v[0] * b[0], v[0] * b[1]) - max(v[1] * b[2], v[1] * b[3])
nv = lambda v: (-v[0], -v[1])
def lBn(b):
    """lower bound of |z|: the larger one of the distances of 0 to the two sides"""
    return max(b[0], -b[1], b[2], -b[3], 0)
uB = lambda b: max(abs(b[0]), abs(b[1])) + max(abs(b[2]), abs(b[3]))
def cbrt_up(x):
    """rational u with u^3 >= x"""
    if x <= 0: return Fr(0)
    y = float(x) if x < Fr(10) ** 300 and x > Fr(1, 10 ** 300) else None; r = (y ** (1 / 3.)) if y else math.exp((math.log(x.numerator) - math.log(x.denominator)) / 3); r *= 1.0005; e = 24 - math.frexp(r)[1]; u = Fr(int(r * 2. ** e) + 1, 1) / Fr(2) ** e
    while u ** 3 < x: u *= Fr(1001, 1000)
    return u
wg = lambda l, p, q: l * p if l >= 0 else l * q
def l2(x):
    """log2 of a positive fraction"""
    n, d = x.numerator, x.denominator; k = n.bit_length() - d.bit_length(); y = Fr(n, d) / Fr(2) ** k; return k + math.log2(float(y))
def ff(x):
    """float of a fraction, cut at 1e300"""
    if x == 0: return 0.
    q = l2(abs(x)); return (1. if x > 0 else -1.) * (2. ** q if -990 < q < 990 else 1e300 if q > 0 else 0.)
class ERow:
    """rectangles of a row and the exact tests (twin of CFEL.segE, CFEL.tailE)"""
    def __init__(s, j, e, B, P4, FH, S, C, uH, uA=None, O5=None):
        s.j, s.e, s.B, s.P4, s.S, s.C, s.uA = j, e, B, P4, S, C, uA; s.uW = uB(FH) * uH ** 2; s.l3 = lBn(FH) ** 3; s.uS = [uB(x) for x in S]; s.uQ = uB(B[1]) if j == 0 else (uB(B[1]), uB(B[2])); mxa = lambda bs: max([abs(z) for b in bs for z in b] + [Fr(1, 10 ** 400)])
        m, mx, mp = mxa(B[3:]), mxa(B[:1]), mxa([P4]); G_ = lambda b, c: [ff(z / c) for z in b]; X_, m_ = G_(B[0], mx), [G_(b, m) for b in B[3:]]; q_ = [G_(b, mx) for b in B[1:3]]; lo = lambda b, sg: np.minimum(sg * VX[:, 0] * b[0], sg * VX[:, 0] * b[1]) - np.maximum(sg * VX[:, 1] * b[2], sg * VX[:, 1] * b[3])
        s.p4 = lo(G_(P4, mp), 1); s.vn = np.abs(VX).sum(1); s.fW = [ff(s.uW * x / mp) for x in s.uS]
        third = lambda q, c: 2. ** min(900., max(-900., (2 * l2(q) / 3 if q else -3000.) + (l2(c) if c else -3000.)))              # q^(2/3) c
        if j == 0: s.fq = third(s.uQ, C / m); s.r4 = ff(s.uQ / s.l3) if s.l3 else None; s.L = dict(X=lo(X_, 1), Qp=lo(q_[0], 1), Qm=lo(q_[0], -1), g=lo(m_[0], 1), Sp=[lo(b, 1) for b in m_[1:4]], Sm=[lo(b, -1) for b in m_[1:4]])
        else: s.fq = (third(s.uQ[0], C * uA / m), ff(s.uQ[1] / s.uQ[0]) if s.uQ[0] else 0.); s.r4 = (ff(s.uQ[0] / s.l3), ff(s.uQ[1] / s.l3)) if s.l3 else None; s.L = dict(P=[[lo(X_, 1), 0 * VX[:, 0], 0 * VX[:, 0], lo(q_[0], -1), lo(q_[1], -1)], [lo(m_[0], -1), lo(m_[1], 1), lo(m_[2], -1), lo(m_[3], -1)]])
        s.O5 = O5
        if O5 is not None: m5_ = mxa(O5); s.o5 = [lo(G_(O5[0], m5_), 1)] + [lo(G_(b, m5_), -1) for b in O5[1:]]
    _f = None
    def fac(s, a, b): return s._f if s._f else (a + 1, b + 1, 1) if s.e > 0 else (1 - b, 1 - a, -1) if b <= 1 else (a - 1, b - 1, 1) if a >= 1 else None
    def fl(s, kd, a, b):
        """float lower bounds for all directions"""
        W = lambda l, p, q: np.where(l >= 0, l * p, l * q); L = s.L
        if kd == 4:
            if s.r4 is None: return None
            if s.j: return np.full(len(VX), 1. - (s.r4[0] + s.r4[1] * b) * b ** 3)
            f = s.fac(a, b); return None if f is None else np.full(len(VX), 1. - s.r4 * f[1] * b ** 3)
        if kd == 2: return W(s.p4, a ** 4, b ** 4) - s.vn * (s.fW[0] + s.fW[1] * b + s.fW[2] * b * b)
        if kd == 5: return None if s.O5 is None else W(s.o5[0], a ** 4, b ** 4) + s.o5[1] + W(s.o5[2], a, b) + W(s.o5[3], a * a, b * b)
        if kd == 3:
            if s.j: P = L['P'][1]; return P[1] + W(P[2], a, b) + W(P[3], a * a, b * b) - s.vn * s.fq[0] * (1. + s.fq[1] * b) ** (2 / 3.) * 1.002 * b
            f = s.fac(a, b)
            if f is None: return None
            f0, f1, g = f; S = L['Sm'] if g > 0 else L['Sp']; return L['g'] + W(S[1], f0, f1) + W(S[2], a * f0, b * f1) - s.vn * s.fq * f1 ** (5 / 3.) * 1.002 * b
        if s.j: P = L['P'][kd]; return sum(W(l, a ** k, b ** k) for k, l in enumerate(P))
        f = s.fac(a, b)
        if f is None: return None
        f0, f1, g = f
        if kd == 0: return L['X'] + W(L['Qm'] if g > 0 else L['Qp'], a ** 3 * f0, b ** 3 * f1)
        S = L['Sm'] if g > 0 else L['Sp']; return W(L['g'], a, b) + W(S[0], f0, f1) + W(S[1], a * f0, b * f1) + W(S[2], a * a * f0, b * b * f1)
    def seg(s, kd, v, a, b):
        """exact; kd 3 leaves u in s.u"""
        s.u = Fr(0)
        if not a < b: return False
        B = s.B; vn = abs(v[0]) + abs(v[1])
        if kd == 4:
            if s.j: return s.l3 > (s.uQ[0] + s.uQ[1] * b) * b ** 3
            f = s.fac(a, b); return f is not None and s.l3 > s.uQ * f[1] * b ** 3
        if kd == 2: return wg(relo(v, s.P4), a ** 4, b ** 4) - vn * s.uW * (s.uS[0] + s.uS[1] * b + s.uS[2] * b * b) > 0
        if kd == 5: u5 = nv(v); return s.O5 is not None and wg(relo(v, s.O5[0]), a ** 4, b ** 4) + relo(u5, s.O5[1]) + wg(relo(u5, s.O5[2]), a, b) + wg(relo(u5, s.O5[3]), a * a, b * b) > 0
        if kd == 3:
            if s.j: q = s.uQ[0] + s.uQ[1] * b; s.u = cbrt_up(q * q); return relo(v, B[4]) + wg(relo(nv(v), B[5]), a, b) + wg(relo(nv(v), B[6]), a * a, b * b) - vn * s.C * s.uA * s.u * b > 0
            f = s.fac(a, b)
            if f is None: return False
            f0, f1, g = f; q = s.uQ * f1; s.u = cbrt_up(q * q); w = nv(v) if g > 0 else v; return relo(v, B[3]) + wg(relo(w, B[5]), f0, f1) + wg(relo(w, B[6]), a * f0, b * f1) - vn * s.C * f1 * s.u * b > 0
        if s.j:
            P = [relo(v, B[0]), 0, 0, relo(nv(v), B[1]), relo(nv(v), B[2])] if kd == 0 else [relo(nv(v), B[3]), relo(v, B[4]), relo(nv(v), B[5]), relo(nv(v), B[6])]; return sum(wg(l, a ** k, b ** k) for k, l in enumerate(P)) > 0
        f = s.fac(a, b)
        if f is None: return False
        f0, f1, g = f; u = nv(v) if g > 0 else v
        if kd == 0: return relo(v, B[0]) + wg(relo(u, B[1]), a ** 3 * f0, b ** 3 * f1) > 0
        return wg(relo(v, B[3]), a, b) + wg(relo(u, B[4]), f0, f1) + wg(relo(u, B[5]), a * f0, b * f1) + wg(relo(u, B[6]), a * a * f0, b * b * f1) > 0
    def tl(s, kd, v, a):
        B = s.B; u = nv(v)
        if s.j:
            P = [relo(v, B[0]), 0, 0, relo(u, B[1]), relo(u, B[2])] if kd == 0 else [relo(u, B[3]), relo(v, B[4]), relo(u, B[5]), relo(u, B[6])]; h = P[-1]
            for l in P[-2:0:-1]:
                if h < 0: return False
                h = l + a * h
            return h >= 0 and P[0] + a * h > 0
        if s.e < 0 and a < 1: return False
        if kd == 0: q = relo(u, B[1]); return q >= 0 and relo(v, B[0]) + q * (a ** 3 * (a + s.e)) > 0
        h = relo(u, B[6])
        if h < 0: return False
        h = relo(u, B[5]) + a * h
        if h < 0: return False
        h = relo(u, B[4]) + a * h; g = relo(v, B[3]); return h >= 0 and g + h >= 0 and a * (g + h) + s.e * h > 0
    def tails(s, a):
        """float candidates (kd, direction)"""
        L = s.L; o = []
        for kd in (1, 0):
            if s.j:
                P = L['P'][kd]; h = P[-1].copy(); ok = h >= 0
                for l in P[-2:0:-1]: h = l + a * h; ok &= h >= 0
                ok &= P[0] + a * h > 1e-9
            else:
                if s.e < 0 and a < 1: continue
                if kd == 0: ok = (L['Qm'] >= 0) & (L['X'] + L['Qm'] * (a ** 3 * (a + s.e)) > 1e-9)
                else: S = L['Sm']; h = S[2].copy(); ok = h >= 0; h = S[1] + a * h; ok &= h >= 0; h = S[0] + a * h; ok &= h >= 0; ok &= (L['g'] + h >= 0) & (a * (L['g'] + h) + s.e * h > 1e-9)
            n = np.nonzero(ok)[0]
            if len(n): o.append((kd, int(n[len(n) // 2])))
        return o
    def cover(s, nmax=30):
        """(segments, tail) exact or None, reached. Steps are searched in the distance from a (from 1 when the factor tau - 1 of row 0 is near its zero)"""
        a = 0.; aF = Fr(0); out = []; z1 = s.j == 0 and s.e < 0
        while len(out) < nmax:
            for kd, k in s.tails(a):
                if s.tl(kd, VT[k], aF): return (out, (kd, k)), a
            cap = z1 and aF < 1; ga = float(1 - aF) if cap else 0.                   # ga = distance to 1, exact also when a rounds to 1
            lo_, hi_ = (1e-14, 1. - 1e-3) if cap else ((float(aF - 1) * 1e-3 + 1e-16 if z1 else a * 1e-3 if a else 1e-9), max(a * 1e5, 1e8))
            # u: for cap the new distance to 1 is ga * u (small u = long step); else the step is u
            def val(kd, u): x = (1. - ga * u) if cap else a + u; return s.fl2(kd, a, x, ga if cap else (float(aF - 1) if z1 else None), ga * u if cap else (float(aF - 1) + u if z1 else None))
            best = (None, None, 0, 0.)
            for kd in (4, 0, 1, 3, 2, 5):
                if kd == 5 and s.O5 is None: continue
                if cap:
                    v = s.fl2(kd, a, 1., ga, 0.)
                    if v is not None and (v > 1e-9).any(): u = 0.
                    else:
                        v = val(kd, hi_)
                        if v is None or not (v > 1e-9).any(): continue
                        x, y = hi_, lo_
                        for _ in range(40):
                            m = math.sqrt(x * y)
                            if (val(kd, m) > 1e-9).any(): x = m
                            else: y = m
                        u = x
                    gain = -u
                else:
                    v = val(kd, lo_)
                    if v is None or not (v > 1e-9).any(): continue
                    v = val(kd, hi_)
                    if (v > 1e-9).any(): u = hi_
                    else:
                        x, y = lo_, hi_
                        for _ in range(45):
                            m = math.sqrt(x * y)
                            if (val(kd, m) > 1e-9).any(): x = m
                            else: y = m
                        u = x
                    gain = u
                if best[1] is None or gain > best[0] + abs(best[0]) * (0. if kd < 2 or kd == 4 else .05): best = (gain, kd, int(np.argmax(val(kd, u) if u else s.fl2(kd, a, 1., ga, 0.))), u)
            g_, kd, k, u = best
            if kd is None: return None, a
            done = False
            for sh in (0., 1e-3, 1e-2, .05, .2, .5):
                if cap:
                    if u == 0.:
                        if sh > 0.: break
                        bF = Fr(1)
                    else:
                        w = u + (1. - u) * sh if sh else u * 1.002; w = ga * w; e_ = 14 - math.frexp(w)[1]; bF = 1 - Fr(int(w * 2. ** e_) + 1, 1) / Fr(2) ** e_
                else:
                    if sh == 0.: continue
                    w = u * (1 - sh); e_ = 14 - math.frexp(w)[1]; st = Fr(int(w * 2. ** e_), 1) / Fr(2) ** e_; bF = aF + st
                    q_ = Fr(int(bF * 2 ** max(0, 22 - math.frexp(float(bF))[1])), 2 ** max(0, 22 - math.frexp(float(bF))[1]))             # shorter fraction where it does no harm
                    if q_ > aF + st / 2: bF = q_
                if bF > aF and s.seg(kd, VT[k], aF, bF): done = True; break
            if not done and cap and u == 0.: return None, a
            if not done: return None, a
            out.append((bF, kd, k, s.u)); a, aF = float(bF), bF
        return None, a
    def fl2(s, kd, a, b, ga, gb):
        """fl with the distances of a and b to 1 given separately (no loss of digits near tau = 1)"""
        if ga is None: return s.fl(kd, a, b)
        s._f = (gb, ga, -1) if a < 1. or gb < ga else (ga, gb, 1)
        try: return s.fl(kd, a, b)
        finally: s._f = None
M125 = D.M125; PRE = float(os.environ.get('ELPRE', '.05')); MW = float(os.environ.get('ELWIDE', '.3')); ONE1 = os.environ.get('ELONE', '1') == '1'; _LOG = open(os.environ['ELLOG'], 'a') if os.environ.get('ELLOG') else None; _CD = {}
def _x(x):
    if isinstance(x, int): return 'r[%d]' % x
    o = x[0]
    if o == 'var': return 'r[%d]' % x[1]
    if o == 'cst': c = complex(x[1] / SC, x[2] / SC) if len(x) > 2 else complex(x[1]); return repr(c.real) if c.imag == 0 else '(%r)' % c
    if o == 'neg': return '(-%s)' % _x(x[1])
    if o == 'pw': return '(%s * %r)' % (_x(x[2]), 2. ** -x[1])
    return '(%s %s %s)' % (_x(x[1]), {'add': '+', 'sub': '-', 'mul': '*'}[o], _x(x[2]))
def _code(st):
    """array code of a slot program (registers r[0 .. 13] given)"""
    L = ['def f(r):']
    for q in st: L.append('    r[%d] = %s' % (q['slot'], '1. / r[%d]' % q['x'] if q['kind'] == 'rcp' else _x(q['x'])))
    d = {}; exec('\n'.join(L), d); return d['f']
def hull(z, m):
    a, b, c, d = float(z.real.min()), float(z.real.max()), float(z.imag.min()), float(z.imag.max()); e = m * max(b - a, d - c) / 2; return Fr(a - e), Fr(b + e), Fr(c - e), Fr(d + e)
class EBox(D.Box):
    at1 = False
    def pre(s, pg, n0, c0, al, m, want=None):
        """None = the pre-test finds a cover for every row (or can not be run); else (open rows, reach, axis shares)"""
        k = (id(pg), c0)
        if k not in _CD:
            st = list(pg.st)
            for i, (j, sg, d) in enumerate(pg.RWS): st += etail(j, sg, d, n0 + NT * i, 6, c0)
            _CD[k] = _code(st)
        r = {i: M125 @ D.poly(z)[0] for i, z in enumerate(s.e14)}
        with np.errstate(all='ignore'):
            _CD[k](r); W_ = {}; s.gr_ = r
            def W(q):
                if q not in W_: z = r[q]; W_[q] = hull(z if isinstance(z, np.ndarray) else np.full(2, complex(z)), m)
                return W_[q]
            op, reach = [], {}; h = W(H_)
            for i, (j, sg, d) in enumerate(pg.RWS):
                n = n0 + NT * i; q4 = [r[n + q] for q in ((5, 6, 7, 8) if j == 0 else (3, 4, 5, 6))]
                if j == 0 and W(n + 3)[0] <= 0: op.append((j, sg)); reach[(j, sg)] = 0.; continue
                S_ = (6, 7, 8) if j == 0 else (4, 5, 6); A_ = [W(n + q) for q in ((9, 10, 10) if j == 0 else (7, 9, 10))]; ok = False; far = 0.; O5 = None
                if j == 0: w5 = r[OFS[(j, sg)]] * r[H_] ** 3; O5 = (hull(r[n + 10] * r[n + 2] * r[d['Gp']], m), hull(w5 * r[n + 6], m), hull(w5 * r[n + 7], m), hull(w5 * r[n + 8], m))
                E_ = [r[n + q] for q in (12, 13, 14, 15)]; pv = [(0., None, 6)]
                for ip_, x in enumerate(q4):
                    w = np.abs(x / x[62] - 1).max() if abs(x[62]) > 0 else 9.
                    if np.isfinite(w) and w < .9: pv.append((w + 1e-9, x, 7 + ip_))
                good = []
                for mm in ((MW, m) if want else (m,)):
                    for w, x, nr in sorted(pv, key=lambda t: t[0])[:5]:
                        if nr in good or len(good) > 1: continue
                        ip = np.ones(125) if x is None else 1. / x; ui = float(np.abs(ip.real).max() + np.abs(ip.imag).max()); H_m = lambda z: hull(z, mm)
                        R = ERow(j, c0 * sg if j == 0 else 0, ([H_m(r[n + q]) for q in ((9, 10, 10) if j == 0 else (7, 9, 10))] if mm != m else A_) + [H_m(z * ip) for z in E_], W(n + 16), W(n + 17), [W(n + q) for q in S_], 3 * uB(W(TH)) * uB(W(d['FS'])) * Fr(ui), uB(h), uB(W(n + 1)) if j else None, O5); c, a = R.cover()
                        if c: ok = True; good.append(nr)
                        else: far = max(far, a)
                        if good and not want: break
                if want: want[(j, sg)] = good
                if not ok: op.append((j, sg)); reach[(j, sg)] = far; break
            if not op: return None
            return op, reach, s.gridshare(pg, n0, op, reach, r)
    def gridshare(s, pg, n0, op, reach, r=None):
        """shares of the three axes in the spread of the numbers of the open rows, from the values on the grid"""
        r = r or s.__dict__.get('gr_'); sh = np.zeros(3)
        if r is None: return np.array([.34, .33, .33])
        with np.errstate(all='ignore'):
            for i, (j, sg, d) in enumerate(pg.RWS):
                if (j, sg) not in op: continue
                n = n0 + NT * i
                for q in ((n + 10, d['Gp'], OFS[(j, sg)], H_, n + 7, n + 8) if j == 0 and reach.get((j, sg), 0.) > .9 else (n + 5, n + 6, n + 7, n + 8, n + 9) if j == 0 else (n + 3, n + 4, n + 5, n + 6, n + 7)):
                    z = r[q]
                    if not isinstance(z, np.ndarray): continue
                    t = np.array([abs(z[112] - z[12]), abs(z[72] - z[52]), abs(z[64] - z[60])]) / 2 / (abs(z[62]) + 1e-300); t = np.nan_to_num(np.minimum(t, 20.), nan=20.); sh += t / (t.sum() + 1e-300)
            return sh / (sh.sum() + 1e-300)
    def o5r(s, n, j, sg, d): W = s.W; h = W(H_); w5 = rmul(rmul(W(OFS[(j, sg)]), h), rmul(h, h)); return (rmul(rmul(W(n + 10), W(n + 2)), W(d['Gp'])), rmul(w5, W(n + 6)), rmul(w5, W(n + 7)), rmul(w5, W(n + 8)))
    def core(s, js, again):
        sgn = s.sgn
        if not again: v = {i: SZ.cen(D.K, z) for i, z in enumerate(s.e14)}; EL.run_pt(SZ.steps(sgn)[:21], v); s.fm = Z.P4.choose({n: v[i] for i, n in enumerate(Z.P4.C0 + Z.P4.BASE)})
        pg = s.pg = Z.prog(sgn, s.fm + s.md, (0, 0) if s.md[0] else (D.KX[D._W[0]],) * 2); _safe(type(pg)); s.pv = {}; s.c0 = {}; n0 = pg.N0; a0 = SZ.cen(D.K, s.e14[9]); c0 = 1 if complex(a0).real > 0 else -1; rows = {}; s.open = []; s.rows = {}; s.cov = []
        def go(pvs):
            st = list(pg.st)
            for i, (j, sg, d) in enumerate(pg.RWS): st += etail(j, sg, d, n0 + NT * i, pvs[(j, sg)], c0)
            return s.run(st)
        def tryrows(pvs, todo):
            for i, (j, sg, d) in enumerate(pg.RWS):
                if (j, sg) not in todo: continue
                n = n0 + NT * i
                if j == 0 and s.W(n + 3)[0] <= 0: s.why = 'tz'; continue
                S_ = (6, 7, 8) if j == 0 else (4, 5, 6); R = ERow(j, c0 * sg if j == 0 else 0, [s.W(n + q) for q in ((9, 10, 10) if j == 0 else (7, 9, 10))] + [s.W(n + q) for q in (12, 13, 14, 15)], s.W(n + 16), s.W(n + 17), [s.W(n + q) for q in S_], 3 * uB(s.W(TH)) * uB(s.W(d['FS'])) * uB(s.W(n + 11)), uB(s.W(H_)), uB(s.W(n + 1)) if j else None, s.o5r(n, j, sg, d) if j == 0 else None)
                c, a = R.cover()
                if c: rows[(j, sg)] = (pvs[(j, sg)], c)
                else: s.reach[(j, sg)] = max(a, s.reach.get((j, sg), 0.))
        s.reach = {}; al = [(j, sg) for j, sg, _ in pg.RWS]; todo = set(al); base = {q: 6 for q in al}
        if PRE >= 0 and not getattr(s, 'flipd', False) and not _LOG:
            PV = {'x': 1} if ONE1 else None
            try: p_ = s.pre(pg, n0, c0, al, PRE, PV)
            except Exception: p_ = None; PV = None                                     # the pre-test never decides alone: on any trouble the exact run answers
            if p_ is not None: s.npre = 1; s.open, s.reach, s.share = p_; s.at1 = any(j == 0 and s.reach[(j, sg)] > .9 for j, sg in s.open); s.why = 'pre ' + ' '.join('%d%+d@%.2g' % (q + (s.reach[q],)) for q in s.open); s.sc = 25.; return
        if PRE >= 0 and ONE1 and not _LOG and not getattr(s, 'flipd', False) and PV and all(PV.get(q) for q in al):
            for rnd in (0, 1):                                                         # v9: one exact run with the pivots of the pre-test, a second one with the next pivot of the rows that failed
                pvs = {q: PV[q][0] if rnd == 0 or q not in todo else PV[q][-1] for q in al}
                if rnd == 1 and all(PV[q][-1] == PV[q][0] for q in todo): break
                if go(pvs) is None: break
                bad = [k for k in pg.UE if SZ.lB(s.W(k)) <= 0]
                if bad: s.why = 'slot %s holds 0' % s.pg.name(bad[0]); s.fs = bad[0]; s.sc = None; s.ewhy(); return
                rows.clear(); tryrows(pvs, set(al)); todo = set(al) - set(rows)
                if not todo: break
            if not todo and len(rows) == 6: s.n1 = 1; return s.fin_(rows, c0, sgn)
            if todo and s.why and s.why.startswith('rcp'): s.ewhy(); return
            if rows or s.reach: s.open = sorted(todo); s.at1 = any(j == 0 and s.reach.get((j, sg), 0.) > .9 for j, sg in s.open); s.why = 'E1 ' + ' '.join('%d%+d@%.2g' % (q + (s.reach.get(q, 0.),)) for q in s.open); s.sc = 30.; s.share = s.gridshare(pg, n0, todo, s.reach); return
            rows.clear(); todo = set(al)
        r = go(base)
        if r is None: s.ewhy(); return
        for k in pg.UE:
            if SZ.lB(s.W(k)) <= 0: s.why = 'slot %s holds 0' % s.pg.name(k); s.fs = k; s.sc = None; return
        s.vals = {(j, sg): [s.val(n0 + NT * i + q) for q in ((5, 6, 7, 8) if j == 0 else (3, 4, 5, 6))] for i, (j, sg, d) in enumerate(pg.RWS)}; tryrows(base, todo); todo -= set(rows); s.keep = None
        # pivots: per open row in the order of the smallest spread
        cand = {}
        for q in todo:
            o = []
            for p, x in enumerate(s.vals[q]):
                with np.errstate(all='ignore'): w = np.abs(x / x[62] - 1).max() if abs(x[62]) > 0 else 9.
                if np.isfinite(w) and w < .9: o.append((w, 7 + p))
            cand[q] = [p for _, p in sorted(o)]
        for rnd in range(4):
            if not todo: break
            pvs = {q: (cand[q][rnd] if q in todo and len(cand[q]) > rnd else rows[q][0] if q in rows else 6) for q in al}
            if all(pvs[q] == 6 for q in todo): break
            r = go(pvs)
            if r is None: continue
            tryrows(pvs, {q for q in todo if pvs[q] != 6}); todo -= set(rows)
        if todo:
            s.at1 = any(j == 0 and s.reach.get((j, sg), 0.) > .9 for j, sg in todo); s.open = sorted(todo); s.why = 'E ' + ' '.join('%d%+d@%.2g' % (q + (s.reach.get(q, 0.),)) for q in s.open); s.sc = 30. + 10. * len(rows) / 6; go(base); q = 0.
            for i, (j, sg, d) in enumerate(pg.RWS):
                if (j, sg) not in todo: continue
                n = n0 + NT * i
                for k in ((n + 10, d['Gp'], OFS[(j, sg)], H_, n + 7, n + 8) if j == 0 and s.reach.get((j, sg), 0.) > .9 else (n + 5, n + 6, n + 7, n + 8, n + 9) if j == 0 else (n + 3, n + 4, n + 5, n + 6, n + 7)): c, e = s.pol(k); z = D.wt(c) / (abs(c[0]) + 1e-300); q = q + np.minimum(z, 20.) / (z.sum() + 1e-300)
            s.share = q / (q.sum() + 1e-300); return
        # one last run with the pivots chosen, exact covers of all rows on it
        fin = {q: rows[q][0] for q in al}
        if go(fin) is None: s.ewhy(); return
        rows.clear(); tryrows(fin, set(al))
        if len(rows) < 6: s.why = 'E last run'; s.sc = 45.; s.share = np.array([.34, .33, .33]); return
        return s.fin_(rows, c0, sgn)
    def fin_(s, rows, c0, sgn):
        s.rows = rows; s.c0v = c0
        if getattr(s, 'flipd', False): s.kind = 'z'; s.sc = 100.; return
        r = s.W(s.pg.OP); sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1); rX = s.W(s.pg.X2R); s.lab = [int(x) for x in LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)]; s.nrun = 1
        if not EM.s_ok(r, sl, sh): s.why = 's bounds'; s.sc = 60.; return
        subs = [(0, s.runtext())]
        for ch in s.lab:
            if ch in D.NEVER or (ch == 31 and sh < 1): continue
            if ch & 18 != 18: s.why = 'law %d' % ch; s.sc = 55.; s.share = np.array([.05, .05, .9]); return
            if any(k == ch & 5 for k, _ in subs): continue
            tx = s.flip(ch & 5); s.nrun += 1
            if tx is None: s.why = 'law run %d' % ch; s.sc = 70.; return
            subs.append((ch & 5, tx))
        s.tx = '{ path := %s, sl := %s, sh := %s, subs := [%s] }' % (G.lpath([(int(a), bool(k)) for a, k in s.rel]), SZ.num(sl), SZ.num(sh), ', '.join('(%d, %s)' % q for q in subs)); s.kind = 'z'; s.sc = 100.
    def ewhy(s):
        if s.share is None: s.share = np.array([.34, .33, .33])
    def flip(s, key):
        e = list(s.e9)
        if key & 4: e[2] = T.cneg(e[2])
        if key & 1: e[3] = T.cneg(e[3])
        rg = SZ.regs(D.K, D.O, e)
        if rg is None: return None
        f = EBox.__new__(EBox); pc, h = s.bx; f.__dict__.update(path=s.path, sgn=s.sgn, up=s.up, rel=s.rel, e9=e, rec=s.rec, md=(1, 1), flipd=True, kind=None, why='', sc=0., share=None, ax=None, e14=e + rg[0], rtx=rg[1])
        f.bx = (pc[:2] + [-pc[2]], h[:2] + [-h[2]]) if key & 4 else s.bx; f.core(D.JS, False)
        def again(md): f.kind = None; f.why = ''; f.sc = 0.; [f.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; f.core(D.JS, True)
        f.more(again)
        return f.runtext() if f.kind == 'z' else None
    def more(s, run):
        tried = {s.md}
        for nx in ((1, 0),):
            if s.kind is not None or s.e14 is None or getattr(s, 'npre', 0): break            # v8: the pre-test does not depend on the mode
            if nx in tried: continue
            tried.add(nx); keep = dict(s.__dict__); s.md = nx; run(nx)
            if s.kind is None and (keep['sc'] or -99) >= (s.sc or -99): s.__dict__.update(keep)
    def runtext(s):
        pg = s.pg; n0 = pg.N0; Lf, mf, yf, td, ld = pg.mode; nd = [35, 36, pg.ix[Z.P4.UB[Lf]], pg.ix[Z.P4.IV[mf] or Z.P4.UB[Lf]]]; tls = []; z = SZ.zz
        for i, (j, sg, d) in enumerate(pg.RWS):
            nd += need(j, n0 + NT * i, d['FS']) + ([n0 + NT * i + 1] if j else []); pv, (segs, tl) = s.rows[(j, sg)]; nd += [n0 + NT * i + 2, OFS[(j, sg)], d['Gp']] if j == 0 and any(q[1] == 5 for q in segs) else []; g = lambda b, kd, k, u=Fr(0): '{ b := %s, kd := %d, vr := %s, vi := %s, u := %s }' % (SZ.num(b), kd, z(VT[k][0]), z(VT[k][1]), SZ.num(u))
            tls.append('{ pv := %d, c0 := %s, segs := [%s], tl := %s }' % (pv, z(s.c0v * SC), ', '.join(g(*q) for q in segs), g(Fr(0), *tl)))
        nd = sorted(set(nd)); K = D.K; O = D.O; rows = ', '.join(G.hull([s.regof[k]] + list(KG3.hd_of(K, O, s.rgs, s.regof, k))) for k in nd); k = 1 if td else 2 ** D.KX[D._W[0]]
        return '{ rg := %s, md := { Lf := %d, mf := %d, yf := %d, td := %d, ld := %d, K0 := %d, KT := %d }, tls := [%s], exL := %s, shs := %s, rows := [%s] }' % (s.rtx, {12: 1, 13: 2, 23: 3}[Lf], {'r13': 1, 'r12': 2, 'd23': 3, 'd12r': 4, 'd13r': 5, 'd12': 6}[mf], yf, td, ld, k, k, ', '.join(tls), G.ilist(s.exl), json.dumps(s.gr['shs']), rows)
def leaf(r, sgn, W, path=()):
    D.setw(int(W))
    if not _LOG: return EBox(DL.full(r, W), [[int(a), int(k)] for a, k in path], sgn, None, 0)
    import time; t0 = time.time(); b = EBox(DL.full(r, W), [[int(a), int(k)] for a, k in path], sgn, None, 0); t1 = time.time(); o = []
    if b.e14 is not None and b.kind != 'm':
        pg = b.pg; a0 = SZ.cen(D.K, b.e14[9]); c0 = 1 if complex(a0).real > 0 else -1; al = [(j, sg) for j, sg, _ in pg.RWS]
        for m in (0., .05, .1, .2, .4):
            t2 = time.time()
            try: p = b.pre(pg, pg.N0, c0, al, m); o.append(('ok' if p is None else 'open %s' % (p[0],), round(time.time() - t2, 4)))
            except Exception as ex: o.append((type(ex).__name__ + str(ex)[:60], 0))
    _LOG.write(json.dumps(dict(path=path, kind=b.kind, why=b.why[:60], secs=round(t1 - t0, 3), pre=o)) + '\n'); _LOG.flush(); return b
