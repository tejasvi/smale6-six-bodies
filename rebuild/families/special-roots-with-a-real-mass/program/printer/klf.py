# klf.py (2026-12-23): EXACT integer twin of HDP1.KLF (KillLF1, KillPoly1, KillPt1, KillChk1, KillCert1) and of F2HD.autoZ; forms = (c, g1, g2, g3, g4, r) with Gaussian integers, scale 2^64
import math
from fractions import Fraction as Fr
Z = (0, 0); T64 = 1 << 64
def nU(a): x, y = abs(a[0]), abs(a[1]); return y + (x + 1) // 2 if x <= y else x + (y + 1) // 2
def nL(a): x, y = abs(a[0]), abs(a[1]); return max(x, y, (x + y) * 45 // 64)
def gadd(a, b): return (a[0] + b[0], a[1] + b[1])
def gsub(a, b): return (a[0] - b[0], a[1] - b[1])
def gneg(a): return (-a[0], -a[1])
def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def grd(a): return (a[0] >> 64, a[1] >> 64)
def l_(f): return nU(f[1]) + nU(f[2]) + nU(f[3]) + nU(f[4])
def add(a, b): return (gadd(a[0], b[0]), gadd(a[1], b[1]), gadd(a[2], b[2]), gadd(a[3], b[3]), gadd(a[4], b[4]), a[5] + b[5])
def sub(a, b): return (gsub(a[0], b[0]), gsub(a[1], b[1]), gsub(a[2], b[2]), gsub(a[3], b[3]), gsub(a[4], b[4]), a[5] + b[5])
def neg(a): return (gneg(a[0]), gneg(a[1]), gneg(a[2]), gneg(a[3]), gneg(a[4]), a[5])
def cst(n): return ((n << 64, 0), Z, Z, Z, Z, 0)
ONE = cst(1)
def mul(a, b):
    ac, bc = a[0], b[0]; al, bl = l_(a), l_(b); f = lambda i: grd(gadd(gmul(ac, b[i]), gmul(bc, a[i])))
    return (grd(gmul(ac, bc)), f(1), f(2), f(3), f(4), (((nU(ac) + al + a[5]) * b[5] + (nU(bc) + bl) * a[5] + al * bl) >> 64) + 11)
def mag(f): return nU(f[0]) + l_(f) + f[5]
def low(f): return nL(f[0]) - (l_(f) + f[5])
class Fail(Exception): pass
def inv(z):
    cx, cy = z[0]; n = cx * cx + cy * cy
    if n == 0: raise Fail('inv0')
    k = (cx * (1 << 128) // n, -(cy * (1 << 128) // n)); h = lambda g: gneg(grd(gmul(grd(gmul(g, k)), k))); w = (k, h(z[1]), h(z[2]), h(z[3]), h(z[4]), 0); e = mag(sub(mul(z, w), ONE))
    if e * 2 > T64: raise Fail('inv')
    return w[:5] + (mag(w) * e // (T64 - e) + 1,)
def sre(f): return abs(f[1][0]) + abs(f[2][0]) + abs(f[3][0]) + nU(f[4]) + f[5]
def sim(f): return abs(f[1][1]) + abs(f[2][1]) + abs(f[3][1]) + nU(f[4]) + f[5]
# ---- polynomials
PLAN = [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3), (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 3), (7, 2), (7, 3), (8, 3), (9, 3), (10, 1), (10, 2), (10, 3), (11, 2), (11, 3), (12, 3), (13, 2), (13, 3),
        (14, 3), (15, 3), (16, 2), (16, 3), (17, 3), (18, 3), (19, 3)]
MON4 = [(d - i, i - j, j) for d in range(5) for i in range(d + 1) for j in range(i + 1)]
def _chk():
    E = [(0, 0, 0)]
    for p, k in PLAN: t = list(E[p]); t[k - 1] += 1; E.append(tuple(t))
    assert E == MON4
_chk()
def mv(k, A, W, f):
    c, g, r = f; G = [g[0] * A, g[1] * A, g[2] * A]; G[k - 1] += c * W; return (c * A >> 64, tuple(x >> 64 for x in G), ((abs(W) * (abs(g[0]) + abs(g[1]) + abs(g[2])) + r * (abs(A) + abs(W))) >> 64) + 5)
def mons(B):
    F = [(T64, (0, 0, 0), 0)]
    for p, k in PLAN: F.append(mv(k, B[2 * k - 2], B[2 * k - 1], F[p]))
    return F
def wsum(F, cs):
    c = g1 = g2 = g3 = r = 0
    for m, a in zip(F, cs): c += a * m[0]; g1 += a * m[1][0]; g2 += a * m[1][1]; g3 += a * m[1][2]; r += abs(a) * m[2]
    return c, g1, g2, g3, r
def cplf(P, F):
    a, b = wsum(F, P[0]), wsum(F, P[1]); return (grd((a[0], b[0])), grd((a[1], b[1])), grd((a[2], b[2])), grd((a[3], b[3])), Z, (a[4] >> 64) + 1 + (b[4] >> 64) + 1 + P[2] + P[3] + 8)
def parLF(k, p, h, A, W): w = ((h * W) >> 64, 0); return ((p + ((h * A) >> 64), 0), w if k == 1 else Z, w if k == 2 else Z, w if k == 3 else Z, Z, 2)
# ---- the cell test of an earlier program (F2HD.DevIntV1)
def sqU(n):
    s = 1 << ((n.bit_length() - 1 if n else 0) // 2 + 1)
    for _ in range(6): s = (s + n // s) // 2 + 1
    return s if n <= s * s else n + 1
P10, P20, P30, P40 = 1 << 10, 1 << 20, 1 << 30, 1 << 40
sqI = lambda x, y: x * x + y * y
def zbOf(f, n): return (f[0][0] >> n, f[0][1] >> n, ((l_(f) + f[5]) >> n) + 3)
def loN(x): return max(0, x >> 34)
def hiN(x): return max(0, x >> 34) + 1
class ZC:
    def __init__(s, om, xi, Y, al, l3, h3): s.om, s.xi, s.Y, s.al, s.l3, s.h3 = om, xi, Y, al, l3, h3
    def W2(s, t): x, y = t * s.om[0], t * s.om[1]; return max(sqI(s.l3 * P40 + x, y), sqI(s.h3 * P40 + x, y))
    def G2(s, u, v, t): x, y = t * s.xi[0] + u, t * s.xi[1] + v; return max(sqI((P30 + s.l3) * P40 + x, y), sqI((P30 + s.h3) * P40 + x, y))
    def cell(s, sg, a, b, p, q):
        if b * 7472 > 2528 * (P30 + p + s.l3): return False
        L = (P30 + s.l3) * P30 + min(p * s.al, q * s.al)
        if L <= 0: return False
        W = sqU(max(s.W2(p), s.W2(q))) + q * s.om[2]; ga, gb = sg * a * P10, sg * b * P10; ua, va, ub, vb = ga * s.Y[0], ga * s.Y[1], gb * s.Y[0], gb * s.Y[1]
        G = sqU(max(s.G2(ua, va, p), s.G2(ua, va, q), s.G2(ub, vb, p), s.G2(ub, vb, q))) + q * s.xi[2] + b * P10 * s.Y[2]; R = (p + s.l3) * P30 + p * s.l3 + (P30 + p + s.l3) * a
        return (P30 + q + s.h3 + b) * W ** 3 * G ** 2 < (R * L) ** 3 * P20
    def auto(s, sg, n, a, b, p, q):
        s.n += 1
        if s.cell(sg, a, b, p, q): return True
        if n == 0 or s.n > 40: return False
        if max(q - p, 0) <= max(b - a, 0): m = (a + b) // 2; return s.auto(sg, n - 1, a, m, p, q) and s.auto(sg, n - 1, m, b, p, q)
        m = (p + q) // 2; return s.auto(sg, n - 1, a, b, p, m) and s.auto(sg, n - 1, a, b, m, q)
def qf(R2, R3, A, E, S, d1, d2, d3):
    A2 = mul(A, A); E2 = mul(E, E); E3 = sub(mul(E2, E), ONE); d2q = mul(d2, d2); d2c = mul(d2q, d2); d1c = mul(mul(d1, d1), d1); d3c = mul(mul(d3, d3), d3); az, ez, k, Y = inv(A2), inv(E2), inv(E3), inv(d2c)
    if low(S) <= 0: raise Fail('S')
    t = add(d2c, mul(sub(A2, ONE), d1c)); tk = mul(t, k); mu = add(mul(sub(add(t, mul(R3, d2c)), mul(add(A2, add(R2, R3)), d3c)), k), mul(R2, mul(az, tk))); xi = add(az, mul(sub(ONE, az), mul(d1c, Y)))
    om = sub(mul(R3, az), mul(mul(add(add(ONE, R3), mul(R2, az)), d2q), sub(az, ez))); return az, om, xi, Y, mu
def lpt(R2, R3, Q):
    az, om, xi, Y, mu = Q
    if sim(mu) < abs(mu[0][1]): return 'im'
    o = ZC(zbOf(om, 24), zbOf(xi, 24), zbOf(Y, 34), (az[0][0] - sre(az)) >> 34, loN(R3[0][0] - sre(R3)), hiN(R3[0][0] + sre(R3))); c, s = mu[0][0], sre(mu); p, q = loN(R2[0][0] - sre(R2)), hiN(R2[0][0] + sre(R2)); o.n = 0
    if not (c + s <= 0 or o.auto(1, 6, loN(c - s), hiN(c + s), p, q)): return None
    o.n = 0
    if not (0 <= c - s or o.auto(-1, 6, loN(-c - s), hiN(-c + s), p, q)): return None
    return 'size'
def pairT(R2, R3, u, h):
    E = add(u[1], h); S = add(u[3], mul(u[4], h)); return lpt(R2, R3, qf(R2, R3, u[0], E, S, mul(E, add(u[5], mul(u[6], h))), mul(S, add(u[7], mul(u[8], h))), mul(E, mul(S, add(u[9], mul(u[10], h))))))
def singT(R2, R3, u): return lpt(R2, R3, qf(R2, R3, u[0], u[1], u[2], mul(u[1], u[3]), mul(u[2], u[4]), mul(u[1], mul(u[2], u[5]))))
# ---- the two zeros
def gdiv(g, t): n = t[0] * t[0] + t[1] * t[1]; return ((g[0] * t[0] + g[1] * t[1]) * (1 << 63) // n, (g[1] * t[0] - g[0] * t[1]) * (1 << 63) // n)
def rootLF(H, t): return (t, gdiv(H[1], t), gdiv(H[2], t), gdiv(H[3], t), Z, 0)
def wd(f, d): return f[:4] + ((d, 0), f[5])
def csqrt(c):   # square root of c / 2^64 at scale 2^64
    x, y = c[0] << 64, c[1] << 64; m = math.isqrt(x * x + y * y); a, b = math.isqrt(max(0, (m + x) >> 1)), math.isqrt(max(0, (m - x) >> 1)); return (a, b if y >= 0 else -b)
ZERO = (Z, Z, Z, Z, Z, 0)
def forms(pc, hh, cps, B):
    F = mons(B); u = [cplf(P, F) for P in cps]; R2 = parLF(1, pc[0], hh[0], B[0], B[1]); return R2, add(ONE, mul(R2, parLF(2, pc[1], hh[1], B[2], B[3]))), u
def leafP(pc, hh, cps, m, x, y, B, fm=None):
    R2, R3, u = fm or forms(pc, hh, cps, B)
    try:
        if m == 0: return mag(u[2]) * T64 <= x * x and pairT(R2, R3, u, wd(ZERO, abs(x))) is not None
        t = (x, y); T = rootLF(u[2], t); lw = low(T)
        if lw <= 0: return False
        rad = mag(sub(u[2], mul(T, T))) * T64 // lw + 1; return pairT(R2, R3, u, wd(T, rad)) is not None and pairT(R2, R3, u, wd(neg(T), rad)) is not None
    except (Fail, ZeroDivisionError): return False
# ---- boxes without a needed point (FLW494.deadB), scale 2^80
Q80 = 1 << 80; qv = lambda a: Fr(a, Q80)
def boxP(pc, hh, B): lo = [(pc[i] * T64 + hh[i] * (B[2 * i] - B[2 * i + 1])) >> 48 for i in range(3)]; hi = [((pc[i] * T64 + hh[i] * (B[2 * i] + B[2 * i + 1])) >> 48) + 1 for i in range(3)]; return lo, hi
def dead(T, CB, ZN):
    (cl, ch) = CB; lo, hi = T; r0, r1, t0, t1, v0, v1 = qv(lo[0]), qv(hi[0]), qv(lo[1]), qv(hi[1]), qv(lo[2]), qv(hi[2])
    if qv(ch[0]) ** 4 < r0 or r1 < qv(cl[0]) ** 4 or (r0 >= 0 and t1 <= 0 and 1 - qv(cl[1]) < r0 * -t1) or (r0 >= 0 and v0 >= 0 and 1 - qv(cl[2]) < r0 * v0): return True
    lam = lambda r, v: v * (3 - 3 * (r * v) + (r * v) ** 2)
    if not (r0 >= 0 and v0 >= 0 and r1 * v1 <= 1): return False
    y, x = lam(r0, v1), lam(r1, v0)
    for n in range(40):
        c = [z for z in ZN if z[0] <= r0 and r1 <= z[1] and z[2] <= -t1 and -t0 <= z[3] and z[4] <= x and x < z[5]]
        if not c: return False
        if any(y <= z[5] for z in c): return True
        x = max(z[5] for z in c)
    return False
FULL = (0, T64 + (1 << 31), 0, T64 + 3 * (1 << 30), 0, T64 + 5 * (1 << 29))   # HDP1.KLF.Bx.top
def halves(B, a): w = B[2 * a + 1]; h = w >> 1; assert h + h == w; L, R = list(B), list(B); L[2 * a] -= h; R[2 * a] += h; L[2 * a + 1] = R[2 * a + 1] = h; return tuple(L), tuple(R)
