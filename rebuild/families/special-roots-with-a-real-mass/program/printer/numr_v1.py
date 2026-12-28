#!/usr/bin/env python3
"""numr_v1.py (2026-12-24; INPUT 3, hD, line 494): exact integer twin of TXR.KXD (numXT, numAG) on the earlier linear forms (klf.py) and of the size test EKSE.KED.szE.
 One common core for the two charts: mass m = k M, second factor k (L + U' / q^3), first factor R + r (R y - L d2q (y - f2)).
   XT (FLW494.certSetX true; a E S P Q Z; bodies 2 and 3 exchanged): r2 = r / q3, r3 = 1 / q3, y = -q3 / N, A2 = -N / q3, f = S, k = 1 / (1 - S^3), U = (A2 - 1) Z^3 (1 + r2 y), V = (A2 + r2 + r3) P^3, M = S^3 (U + L Q^3 E^3) - V E^3, d2q = Q^2 E^2;  uses the row S^3 N = a^2 E^3 + r
   D  (FLW494.certSetD, certSetS; a e s p q z): y = 1 / a^2, f = 1 / e, k = 1 / (1 - f^3), U = (a^2 - 1) p^3 (1 + r y), V = (a^2 + r + R) z^3, M = U + s^3 (L q^3 f^3 - V), d2q = s^2 q^2;  uses the row s^3 N = a^2 + r e^3
 nothing is divided by E, S (XT) or s (D)."""
import klf as K
T = 1 << 64; mul, add, sub, inv, neg, mag, low, ONE = K.mul, K.add, K.sub, K.inv, K.neg, K.mag, K.low, K.ONE
def szE(r, R, m, X, W, L, out=None):
    m1 = mag(m); m0 = max(0, low(m)); rU = mag(r); RU = mag(R); rL = max(0, low(r)); RL = max(0, low(R)); Ll = max(0, low(L)); M1 = T + rU + RU + m1; w = mag(W); x = mag(X); P = rL + RL + (rL * RL >> 64) + ((T + rL + RL) * m0 >> 64)
    c1 = 10000 * m1 <= 2528 * (T + rL + RL + m1); a, b = M1 * w ** 3 * x ** 2, (P * Ll) ** 3
    if out is not None:
        out.update(mass=m1 / T, mlow=m0 / T, W=w / T, X=x / T, L=Ll / T, ratio=a / max(1, b), kap=int(c1))
    return c1 and a < b
def core(r, R, y, L, f2, k, d2q, M, U1, Q3, out=None):
    m = mul(k, M)
    if K.sim(m) < abs(m[0][1]):
        return 'i'
    X = mul(k, add(L, mul(U1, inv(Q3)))); W = add(R, mul(r, sub(mul(R, y), mul(mul(L, d2q), sub(y, f2)))))
    return 'c' if szE(r, R, m, X, W, L, out) else None
def cube(z): return mul(mul(z, z), z)
def numXT(r, q3, a, E, S, P, Q, Z, out=None):
    N = add(mul(a, a), r); S2 = mul(S, S); S3 = mul(S2, S); D3 = sub(ONE, S3); R3 = inv(q3); R2 = mul(r, R3); y = neg(mul(q3, inv(N))); A2 = neg(mul(N, R3)); k = inv(D3)
    O1 = add(ONE, mul(R2, y)); L = add(O1, R3); E2 = mul(E, E); E3 = mul(E2, E); Q2 = mul(Q, Q); Q3 = mul(Q2, Q); U = mul(mul(sub(A2, ONE), cube(Z)), O1); V = mul(add(A2, add(R2, R3)), cube(P))
    return core(R2, R3, y, L, S2, k, mul(Q2, E2), sub(mul(S3, add(U, mul(L, mul(Q3, E3)))), mul(V, E3)), sub(U, V), Q3, out)
def numAG(r, R, a, e, s, p, q, z, out=None):
    A2 = mul(a, a); f = inv(e); f2 = mul(f, f); f3 = mul(f2, f); D3 = sub(ONE, f3); y = inv(A2); k = inv(D3)
    O1 = add(ONE, mul(r, y)); L = add(O1, R); s2 = mul(s, s); s3 = mul(s2, s); Q2 = mul(q, q); Q3 = mul(Q2, q); U = mul(mul(sub(A2, ONE), cube(p)), O1); V = mul(add(A2, add(r, R)), cube(z))
    return core(r, R, y, L, f2, k, mul(s2, Q2), add(U, mul(s3, sub(mul(L, mul(Q3, f3)), V))), sub(U, V), Q3, out)
NUM = {'XT': numXT, 'D': numAG}
FULL = (0, T + (1 << 31), 0, T + 3 * (1 << 30), 0, T + 5 * (1 << 29))
def parse(l):
    f = l.split(); nm, side, cls, nu = f[0], f[1], int(f[2]), int(f[3]); pc = [int(x) for x in f[6:9]]; h = [int(x) for x in f[9:12]]; P = []; j = 18
    for _ in range(nu):
        P.append((list(map(int, f[j:j + 35])), list(map(int, f[j + 35:j + 70])), int(f[j + 70]), int(f[j + 71]))); j += 72
    assert j == len(f), (nm, j, len(f)); return nm, side, cls, nu, pc, h, P
def box(kd, pc, h, P, B, out=None):
    F = K.mons(B); r = K.parLF(1, pc[0], h[0], B[0], B[1]); R = add(ONE, mul(r, K.parLF(2, pc[1], h[1], B[2], B[3]))); u = [K.cplf(x, F) for x in P]
    try:
        return NUM[kd](r, R, *u, out=out), u
    except (K.Fail, ZeroDivisionError):
        if out is not None:
            out['fail'] = 1
        return None, u
def search(kd, pc, h, P, dmax=14, nmax=400):
    """tree over the whole box: axis = the one whose two halves look best (score = widths of the six unknowns)"""
    n = [0, 0]; O = []
    def rec(B, dep):
        n[0] += 1; w, u = box(kd, pc, h, P, B)
        if w:
            n[1] += 1; return ('l', w)
        if dep >= dmax or n[0] > nmax:
            O.append(B); return ('o',)
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]; a = max(range(3), key=lambda i: v[i]); x, y = K.halves(B, a); return ('n', a, rec(x, dep + 1), rec(y, dep + 1))
    t = rec(FULL, 0); return (None if O else t), n, O
