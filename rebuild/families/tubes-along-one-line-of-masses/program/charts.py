"""Three systems of coordinates in the parameter s = 1 / (1 + 99 c) for the zeros whose coordinates grow or shrink like powers of the mass."""
import math
import numpy as np
import interval_kit as G
import chain_search as Zg

SC = 2 ** 80
N = 10
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def ci(k):
    return ('cst', int(k) * SC, 0)


def cc(re, im):
    return ('cst', int(re) * SC, int(im) * SC)


def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)


def prod(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = mul(r, x)
    return r


def sm(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = add(r, x)
    return r


def cch_ce():
    s = ('var', 0)
    p0, k1, d2, d3, q01, q02, q03, q12, q13, R23 = (('var', 1 + j) for j in range(10))
    s2 = mul(s, s)
    s3 = mul(s2, s)
    s6 = mul(s3, s3)
    E1 = sub(mul(k1, s2), mul(ci(75), p0))
    B = sm(mul(ci(300), s6), prod(p0, k1, s2), mul(ci(-75), mul(p0, p0)))
    r = []
    r.append(sm(k1, mul(ci(25344), d2), mul(ci(25600), d3)))
    r.append(sub(prod(q01, B, q01, B, q01), ci(90000)))
    for (q, dx) in ((q02, d2), (q03, d3)):
        A2 = add(s3, mul(p0, dx))
        r.append(sub(prod(q, A2, q, A2, q), ci(1)))
    for (q, dx) in ((q12, d2), (q13, d3)):
        C2 = sm(mul(ci(300), s3), prod(k1, s2, dx), mul(ci(-75), mul(p0, dx)))
        r.append(sub(prod(q, C2, q, C2, q), ci(90000)))
    q23 = add(ci(1), mul(d2, d3))
    r.append(sub(prod(R23, R23, R23, q23, q23), ci(1)))
    cmp_ = sm(mul(E1, q01), prod(ci(25344), d2, q02), prod(ci(25600), d3, q03))
    r.append(sm(prod(ci(150), p0, q01), mul(ci(-1), prod(k1, s2, q01)), prod(ci(25344), d2, sub(q12, q02)), prod(ci(25600), d3, sub(q13, q03))))
    r.append(sub(sm(prod(ci(75), p0, q02), mul(E1, q12), prod(ci(25600), d3, R23)), mul(s2, cmp_)))
    r.append(sub(sm(prod(ci(75), p0, q03), mul(E1, q13), prod(ci(25344), d2, R23)), mul(s2, cmp_)))
    return r


def cch_from_u(u, s):
    d0, d1, d2, d3, R01, R02, R03, R12, R13, R23 = u
    return np.array([d0 * s ** 3, (75 * d0 + 300 * d1) * s, d2, d3, R01 / s ** 4, R02 / s ** 2, R03 / s ** 2, R12 / s ** 2, R13 / s ** 2, R23],
                    dtype=complex)


def far2_slots(h):
    o = 2 if h == 3 else 3
    iR = {pr: 4 + k for k, pr in enumerate(PAIRS)}
    return o, iR


def far2_ce(h, dinf_im):
    o, iR = far2_slots(h)
    s = ('var', 0)
    V = [('var', 1 + j) for j in range(10)]
    y0, tau, dO, sg = V[0], V[1], V[o], V[h]
    rho, R0o, rh0h, R1o, rh1h, R23 = V[iR[(0, 1)]], V[iR[(0, o)]], V[iR[(0, h)]], V[iR[(1, o)]], V[iR[(1, h)]], V[iR[(2, 3)]]
    s2 = mul(s, s)
    s3 = mul(s2, s)
    d0 = add(cc(0, dinf_im), mul(y0, s))
    P01 = sub(mul(tau, s3), ci(1))            # = d0 d1
    P0h = sub(mul(sg, s), ci(1))              # = d0 dh
    mO = 25344 if o == 2 else 25600
    mH = 25600 if h == 3 else 25344
    r = [None] * 10
    # row 0 x s d0: 75 s d0^2 + 300 s d0 d1 + mO d0 dO + mH d0 dh
    r[0] = sm(prod(ci(75), s, d0, d0), prod(ci(300), s, P01), prod(ci(mO), d0, dO), mul(ci(mH), P0h))
    # pair rows
    for k, (a, b) in enumerate(PAIRS):
        pass
    # (0,1): R01^3 (1 + d0 d1)^2 - 1 = rho^3 tau^2 - 1   [x 1]
    r[4 + 0 - 3] = sub(prod(rho, tau, rho, tau, rho), ci(1))
    # (0,o): R0o^3 (1 + d0 dO)^2 - 1
    q0o = add(ci(1), mul(d0, dO))
    r[1 + PAIRS.index((0, o))] = sub(prod(R0o, q0o, R0o, q0o, R0o), ci(1))
    # (0,h): R0h^3 (1 + d0 dh)^2 - 1 = rh^3 sg^2 / s - 1  -> x s: rh sg rh sg rh - s
    r[1 + PAIRS.index((0, h))] = sub(prod(rh0h, sg, rh0h, sg, rh0h), s)
    # (1,o): R1o^3 (1 + d1 dO)^2 - 1, d1 = P01 / d0 -> x d0^2: R1o^3 (d0 + P01 dO)^2 - d0^2
    q1o = add(d0, mul(P01, dO))
    r[1 + PAIRS.index((1, o) if o > 1 else (o, 1))] = sub(prod(R1o, q1o, R1o, q1o, R1o), mul(d0, d0))
    # (1,h): R1h^3 (1 + d1 dh)^2 - 1, 1 + d1 dh = (d0^2 + P01 P0h) / d0^2 = s Q1 / d0^2 with the cancellation-free
    #   Q1 = 2 dinf y0 + y0^2 s - sg - tau s^2 + tau sg s^3 (dinf^2 = -1), R1h = rh1h / s -> x s d0^4: rh^3 Q1^2 - s d0^4
    Q1 = sm(prod(cc(0, 2 * dinf_im), y0), prod(y0, y0, s), mul(ci(-1), sg), mul(ci(-1), mul(tau, s2)), prod(tau, sg, s3))
    r[1 + PAIRS.index((1, h))] = sub(prod(rh1h, Q1, rh1h, Q1, rh1h), prod(s, d0, d0, d0, d0))
    # (2,3) = (o,h) pair: R23^3 (1 + dO dh)^2 - 1, dh = P0h / d0 -> x d0^2: R23^3 (d0 + dO P0h)^2 - d0^2
    q23 = add(d0, mul(dO, P0h))
    r[6] = sub(prod(R23, q23, R23, q23, R23), mul(d0, d0))
    # rows 7-9: a = 1, 2, 3: sum_{b != a} M_b d_b R_ab - cm, cm = sum_{b != 0} M_b d_b R_0b, all x s^3 d0 (W = 1 / s, M = 75, 300, 25344 / s, 25600 / s)
    # x d0 terms: M0 d0 R -> 75 d0^2 R ; M1 d1 R -> 300 P01 R ; Mo do R -> (mO / s) d0 dO R ; Mh dh R -> (mH / s) P0h R
    # R01 = rho / s^2, R0h = rh0h / s, R1h = rh1h / s.  Multiply everything by s^3:
    #   term(b, R) with R carrying its own s-power; we build each term as (coefficient CE) * R_scaled * s^k.
    def Rof(a, b):
        a, b = min(a, b), max(a, b)
        if (a, b) == (0, 1):
            return rho, -2
        if (a, b) == (0, h):
            return rh0h, -1
        if (a, b) == (1, h):
            return rh1h, -1
        return V[iR[(a, b)]], 0

    def term(b, a):
        R, eR = Rof(a, b)
        if b == 0:
            c, ec = prod(ci(75), d0, d0), 0
        elif b == 1:
            c, ec = mul(ci(300), P01), 0
        elif b == o:
            c, ec = prod(ci(mO), d0, dO), -1
        else:
            c, ec = mul(ci(mH), P0h), -1
        k = 3 + eR + ec            # power of s after x s^3
        assert k >= 0
        t = mul(c, R)
        for _ in range(k):
            t = mul(t, s)
        return t
    cm = sm(term(1, 0), term(o, 0), term(h, 0))
    for a in (1, 2, 3):
        bs = [b for b in range(4) if b != a]
        r[6 + a] = sub(sm(*[term(b, a) for b in bs]), cm)
    return r


def far2_from_u(u, s, h, dinf_im):
    o, iR = far2_slots(h)
    d = u[:4]
    v = np.array(u, dtype=complex).copy()
    dinf = 1j * dinf_im
    v[0] = (d[0] - dinf) / s
    v[1] = (1 + d[0] * d[1]) / s ** 3
    v[o] = d[o]
    v[h] = (1 + d[0] * d[h]) / s
    v[iR[(0, 1)]] = u[iR[(0, 1)]] * s ** 2
    v[iR[(0, h)]] = u[iR[(0, h)]] * s
    v[iR[(1, h)]] = u[iR[(1, h)]] * s
    return v


def a2s_ce(param):
    p = ('var', 0)
    d0, d1, v2, v3 = (('var', 1 + j) for j in range(4))
    R = {pr: ('var', 5 + k) for k, pr in enumerate(PAIRS)}
    ONE = ci(1)
    md = [mul(ci(75), d0), mul(ci(300), d1), mul(ci(25344), v2), mul(ci(25600), v3)]
    r = [sm(*md)]
    if param == 'c':
        W = add(ci(1), mul(ci(99), p))
        W2 = mul(W, W)
        fac = {(0, 1): (add(ONE, mul(d0, d1)), ONE), (0, 2): (add(W, mul(d0, v2)), W2), (0, 3): (add(W, mul(d0, v3)), W2),
               (1, 2): (add(W, mul(d1, v2)), W2), (1, 3): (add(W, mul(d1, v3)), W2), (2, 3): (add(W2, mul(v2, v3)), mul(W2, W2))}
    else:
        s = p
        fac = {(0, 1): (add(ONE, mul(d0, d1)), ONE), (0, 2): (add(ONE, prod(s, d0, v2)), ONE), (0, 3): (add(ONE, prod(s, d0, v3)), ONE),
               (1, 2): (add(ONE, prod(s, d1, v2)), ONE), (1, 3): (add(ONE, prod(s, d1, v3)), ONE), (2, 3): (add(ONE, prod(s, s, v2, v3)), ONE)}
    for pr in PAIRS:
        q, rhs = fac[pr]
        Rp = R[pr]
        r.append(sub(prod(Rp, q, Rp, q, Rp), rhs))

    def Rab(a, b):
        return R[(min(a, b), max(a, b))]
    cm = sm(mul(md[1], Rab(0, 1)), mul(md[2], Rab(0, 2)), mul(md[3], Rab(0, 3)))
    for a in (1, 2, 3):
        r.append(sub(sm(*[mul(md[b], Rab(a, b)) for b in range(4) if b != a]), cm))
    return r


def a2s_from_u(u, p, param):
    W = (1 + 99 * p) if param == 'c' else 1.0 / p
    v = np.array(u, dtype=complex).copy()
    v[2] = u[2] * W
    v[3] = u[3] * W
    return v


S_LO = 0.000999


class CSys(Zg.Sys):
    def __init__(self, F):
        self.kind = 'chart'
        self.F = F
        self.f_np = None
        self.slopes = [[G.slope3(F[i], 1 + j, 11) for j in range(N)] for i in range(N)]


def next_bb_s(b, dt):
    """next even breakpoint in s; the last breakpoint is exactly 2^80 (s = 1)"""
    s = b / SC
    return min(Zg.even_ceil(min(s * math.exp(dt), 1.0) * SC), SC)


def track_down(sy, v, s_to):
    s, ls, dl = 1.0, 0.0, 0.01
    lt = math.log(s_to)
    while ls > lt + 1e-15:
        step = max(dl, 1e-9)
        ln = max(lt, ls - step)
        sn = math.exp(ln)
        V = sy.tangent(v, s)
        vp = v + V * (sn - s)
        vn = sy.newton(vp, sn, it=30)
        rel = np.max(np.abs(vn - vp) / np.maximum(1e-12, np.abs(vn)))
        if np.all(np.isfinite(vn)) and rel < 1e-3:
            v, s, ls = vn, sn, ln
            dl = min(dl * 1.5, 0.05)
        else:
            dl *= 0.5
            if dl < 1e-10:
                raise RuntimeError('track stuck at s %.6g' % s)
    return v
