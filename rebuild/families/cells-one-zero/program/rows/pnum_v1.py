"""Numbers of the last test in the form P (one body heavy): exact copies of the Lean tests."""
from fractions import Fraction as Q
import math, collections
F = lambda q: ('%d' % q.numerator if q.denominator == 1 else '%d/%d' % (q.numerator, q.denominator)); FP = lambda q: '(%s)' % F(q) if q < 0 or q.denominator != 1 else F(q)
def rt(n, up, bits=60):      # rational bound of sqrt(n), n Fraction >= 0
    s = math.isqrt((n.numerator << (2 * bits)) // n.denominator); return Q(s + 1 if up else s, 1 << bits)
dn = lambda q, b: Q(math.floor(q * 2 ** b), 2 ** b); up = lambda q, b: Q(math.ceil(q * 2 ** b), 2 ** b)
def pnum(NU, PHI, D, w, exch):
    (eL, eH), (mL, mH), (kL, kH) = [(D[i][0] - D[i][2], D[i][0] + D[i][2]) for i in (8, 9, 10)]; mL = max(mL, Q(0)); assert eL > 0 and kL > 0, 'interval'
    A_, B_, C_ = (((mL**2 / (eH**2 * kH), mH**2 / (eL**2 * kL)), (1 / kH, 1 / kL), (mL**2 / kH, mH**2 / kL)) if exch else ((mL**2 / eH**2, mH**2 / eL**2), (kL, kH), (mL**2, mH**2)))
    A_, B_, C_ = [(max(dn(lo, 48), Q(0)), up(hi, 48)) for lo, hi in (A_, B_, C_)]; t = up(A_[1] + B_[1] + C_[1], 24); assert 2 * t <= 1, 'heavy'; qd = []
    for i in (0, 1, 12): c, mc, ld, r = NU.quot(D[i], D[2]); assert NU.quotChk(D[i], D[2], mc, ld, r), 'quotChk'; qd.append((c[0], c[1], r))
    R = [qd[2], qd[0], D[4], qd[1], D[5], D[3]] if exch else [qd[2], D[4], qd[0], D[5], qd[1], D[3]]
    n = [up(rt(u * u + v * v, 1), 30) for u, v, r in R]; mono = lambda m, e: A_[e]**m[0] * B_[e]**m[1] * C_[e]**m[2]
    def ev(L):
        x = y = rr = Q(0)
        for co, (u, v, r), nn in zip(L, R, n): lo = sum(f * mono(m, 0 if g > 0 else 1) * g for g, *m, f in co); hi = sum(f * mono(m, 1 if g > 0 else 0) * g for g, *m, f in co); mid, hf = Q(lo + hi) / 2, Q(hi - lo) / 2; x += mid * u; y += mid * v; rr += (abs(mid) + hf) * r + hf * nn
        q = x * x + y * y; return dn(rt(q, 0) - rr, 40), up(rt(q, 1) + rr, 40)
    f = [ev(PHI['F%d' % k])[0] for k in range(3)]; g3 = ev(PHI['F3'])[1]; s = [ev(PHI['S%d' % k])[1] for k in range(3)]
    assert min(f) > 0 and all(2 * g3 * (2 * t)**4 <= a for a in f) and all(2 * b * (2 * t)**2 <= a for a, b in zip(f, s)), 'P'
    return '{ a0 := %s, a1 := %s, b0 := %s, b1 := %s, c0 := %s, c1 := %s,\n    D := [%s],\n    t := %s, f0 := %s, f1 := %s, f2 := %s, g3 := %s, s0 := %s, s1 := %s, s2 := %s }' % (*map(F, A_ + B_ + C_), ', '.join('(%s, %s, %s, %s)' % (F(u), F(v), F(r), F(nn)) for (u, v, r), nn in zip(R, n)), *map(F, [t] + f + [g3] + s))
PHI = {   # coefficient of R01 R02 R03 R12 R13 R23 as lists of (sign, a-power, b-power, c-power, factor)
 'F0': [[(1,1,0,0,1),(1,2,0,0,1),(1,1,1,0,1)], [(1,0,1,0,1),(1,1,1,0,1),(1,0,2,0,1)], [(1,0,0,0,1),(1,1,0,0,1),(1,0,1,0,1)], [(-1,1,1,0,1)], [(-1,1,0,0,1)], [(-1,0,1,0,1)]],
 'F1': [[(1,0,0,1,1),(1,0,0,2,1),(1,0,1,1,1)], [(-1,0,1,1,1)], [(-1,0,0,1,1)], [(1,0,1,0,1),(1,0,1,1,1),(1,0,2,0,1)], [(1,0,0,0,1),(1,0,0,1,1),(1,0,1,0,1)], [(-1,0,1,0,1)]],
 'F2': [[(-1,1,0,1,1)], [(1,0,0,1,1),(1,0,0,2,1),(1,1,0,1,1)], [(-1,0,0,1,1)], [(1,1,0,0,1),(1,1,0,1,1),(1,2,0,0,1)], [(-1,1,0,0,1)], [(1,0,0,0,1),(1,0,0,1,1),(1,1,0,0,1)]],
 'F3': [[(-1,1,0,1,1)], [(-1,0,1,1,1)], [(1,0,0,2,1),(1,1,0,1,1),(1,0,1,1,1)], [(-1,1,1,0,1)], [(1,1,0,1,1),(1,2,0,0,1),(1,1,1,0,1)], [(1,0,1,1,1),(1,1,1,0,1),(1,0,2,0,1)]]}
MU2 = [(1,0,0,0,1),(1,1,0,0,2),(1,0,1,0,2),(1,0,0,1,2),(1,2,0,0,1),(1,0,2,0,1),(1,0,0,2,1),(1,1,1,0,2),(1,1,0,1,2),(1,0,1,1,2)]
def _collect(*L):
    d = collections.defaultdict(int)
    for l in L:
        for g, i, j, k_, f in l: d[(i, j, k_)] += g * f
    return [(1 if v > 0 else -1, *m, abs(v)) for m, v in d.items() if v]
PHI.update({'S%d' % k: [_collect(PHI['F%d' % k][i], PHI['F3'][i], [(-g, *m, f) for g, *m, f in MU2] if i == {0: 2, 1: 4, 2: 5}[k] else []) for i in range(6)] for k in range(3)})
