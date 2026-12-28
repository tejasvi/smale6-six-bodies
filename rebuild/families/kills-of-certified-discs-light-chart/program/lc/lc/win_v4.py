"""win_v1.py (maker07, 2026-12-24; exec'd after kitrun): FLOAT TWIN OF THE WINDOWS IN T (rule for a label: relation 1 and the energy law in the numbers Xi = B0^3 / m5^4, G = E m5 / B0^2, k; b* = -(1/3) k B0):
27 T^3 z1 = k^3 Xi, z1 = (1 + r) T + al^3;  (9 G T + kap k^2)^3 Xi^2 = 729 T^6 om, om real >= (r T + 1 + r)^3 / (1 + (1 + r) T).
winlab(..) -> list of break points (T) and, for label 1, of tau = T / k, or None.  Rectangular balls RI: centre, radius of the real part, radius of the imaginary part."""
class RI:
    __slots__ = ('c', 'a', 'b')
    def __init__(s, c, a=0., b=0.): s.c, s.a, s.b = complex(c), float(a), float(b)
    def __add__(s, o): return RI(s.c + o.c, s.a + o.a, s.b + o.b)
    def __sub__(s, o): return RI(s.c - o.c, s.a + o.a, s.b + o.b)
    def __mul__(s, o):
        x, y, u, v = abs(s.c.real), abs(s.c.imag), abs(o.c.real), abs(o.c.imag)
        return RI(s.c * o.c, x * o.a + u * s.a + s.a * o.a + y * o.b + v * s.b + s.b * o.b, x * o.b + v * s.a + s.a * o.b + y * o.a + u * s.b + s.b * o.a)
    def sc(s, t): return RI(s.c * t, s.a * t, s.b * t)
    def off0(s):
        """ratio of the distance from 0 (> 1: does not hold 0)"""
        return max(abs(s.c.real) / max(s.a, 1e-300), abs(s.c.imag) / max(s.b, 1e-300))
def ri_iv(lo, hi): return RI((lo + hi) / 2, (hi - lo) / 2)
def ri_km(x): d = np.abs(x.c[1:].real).sum(), np.abs(x.c[1:].imag).sum(); return RI(x.c[0], d[0] + x.er, d[1] + x.ei)
def ri_pol(F, L, ql):
    """the number comb(L) as a ball; ql = (centre, log model) of q (sign known) or of None"""
    ar, c, er, ei, lg, ex = F.prod(L)
    if ex and (ql is None or ex % 2 and len(ql) > 2):     # no logarithm of q: for a power >= 0 the ball around 0
        a1 = float(np.abs(c.real).sum()) + er
        if ex < 0 or a1 > 4: return None
        z = math.exp(lg + ex * math.log(F.QS)) * (8 / (8 - a1)) ** 8; return RI(0., z, z)
    if ex:
        lg += ex * math.log(abs(ql[0])); ar += ex * math.atan2(ql[0].imag, ql[0].real); c = c + ex * ql[1].c; er += abs(ex) * ql[1].er; ei += abs(ex) * ql[1].ei
    a1, b1 = float(np.abs(c.real).sum()) + er, float(np.abs(c.imag).sum()) + ei
    if a1 > 4 or b1 > 1.5 or abs(lg) > 80: return None
    E = (8 / (8 - a1)) ** 8; z = cmath.exp(complex(lg, ar)); return RI(z) * RI(1., E - 1 + b1 * b1 / 2, E * b1)
def LG_(W, g, h): return [(3, 1), (2, 1), (1, 2), (10, 3), (4, -2), (5, -2), (6, 2), (7, 2), (8, 2), (9, 2), (W, -2), (h, -2), (12, 2), (g, 2), (11, 4)]
WLAB = [(13, 12, None), (14, 12, None), (15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22)]
class WinT:
    """tests for one label"""
    def __init__(s, Xi, G, r, a3, k, R):
        s.Xi, s.G, s.a3, s.k, s.R = Xi, G, a3, k, R; s.r = r; s.r1 = RI(1.) + ri_iv(*r); s.kap = ri_iv(r[0] / (1 + r[0]), r[1] / (1 + r[1])); K = ri_iv(*k); s.K = K; s.k3X = K * K * K * Xi; s.kk = s.kap * K * K; s.kk1 = s.kap * K; s.X2 = Xi * Xi
        s.tst = 0
    def om(s, t0, t1): return (s.r[0] * t0 + 1 + s.r[0]) ** 3 / (1 + (1 + s.r[1]) * t1)
    def win(s, t0, t1):
        """no T in [t0, t1]"""
        s.tst += 1; T = ri_iv(t0, t1); T3 = T * T * T; z1 = s.r1 * T + s.a3; A = (T3 * z1).sc(27.) - s.k3X
        if A.off0() >= s.R: return True
        H = (s.G * T).sc(9.) + s.kk; Z = H * H * H * s.X2
        return abs(Z.c.imag) >= s.R * Z.b or Z.c.real + s.R * Z.a < 729 * t0 ** 6 * s.om(t0, t1)
    def tail(s, tn): U = ri_iv(0., 1 / tn); return ((s.r1 + s.a3 * U).sc(27.) - s.k3X * U * U * U * U).off0() >= s.R
    def cover(s, t0, tn, lim=.004, mx=160):
        """break points t0 < .. < tn or None (then the open window)"""
        o, st = [t0], [(t0, tn)]
        while st:
            a, b = st.pop()
            if s.win(a, b): o.append(b); continue
            if b - a < lim * b or len(o) + len(st) > mx or s.tst > 4 * mx: s.bad = (a, b); return None
            m = math.sqrt(a * b) if a > .2 * b else (a + b) / 2; st += [(m, b), (a, m)]
        return o
    def full(s):
        z = abs(s.k3X.c) + s.k3X.a + s.k3X.b
        if not z >= 0: s.bad = ('negative radius', z); return None      # maker04 then: a complex fourth root stopped whole tasks
        tn = max(4 * (z / 27) ** .25, 3 * (abs(s.a3.c) + s.a3.a + s.a3.b), .5)
        for _ in range(12):
            if s.tail(tn): break
            tn *= 1.5
        else: s.bad = ('tail', tn); return None
        return s.cover(0., tn)
def winlab(F, lf, ql, j, R):
    """label j = 0 .. 5 (1+, 1-, w+, w-, w'+, w'-)"""
    W, g, h = WLAB[j]; s0, s1 = lf.s0, min(lf.s1, 1.)
    if j < 2: Xi, G = ri_pol(F, Lb(W), ql), ri_pol(F, Lp(W), ql); al = ri_iv((1 + s1 * s1) / s1, (1 + s0 * s0) / s0); al = al if j == 0 else al.sc(-1.); al = RI(al.c, abs(al.a), 0.); k = (1 - s1 ** 4, 1 - s0 ** 4)
    else:
        Xi, G = ri_pol(F, [(i, -m) for i, m in Lw2(W, g, h)], ql), ri_pol(F, LG_(W, g, h), ql); a = ri_km(lf.A2[0]); al = a if j < 4 else RI(a.c.conjugate(), a.a, a.b); al = al if j in (2, 4) else RI(-al.c, al.a, al.b); k = (1., 1.)
    if Xi is None or G is None: return None, None
    nol = lambda L: (lambda e: e != 0 and (ql is None or e % 2 != 0 and len(ql) > 2))(F.prod(L)[5]); gz = nol(Lp(W) if j < 2 else LG_(W, g, h))
    if nol(Lb(W) if j < 2 else Lw2(W, g, h)): return None, None        # Lean takes X only with its phase
    w = WinT(Xi, G, (s0 * s0, s1 * s1), al * al * al, k, R); w.gz = gz; return w.full(), w
