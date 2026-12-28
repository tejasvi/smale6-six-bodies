"""cubes.py: the nine numbers of the member Y over a cube (Re Y, Im Y, z), as polynomials of degree 5 with a radius, computed step by step as the
Lean functions do it. A piece is given by the lists LS (thirteen polynomials in three variables, whole numbers in units of 2^-64), their errors eps, a
scale n, and, where the cubes follow a curve, the polynomial sh of that curve."""
import numpy as np

U = 2. ** 64


class Kit:
    """polynomials of degree at most D in three variables: real part, imaginary part, and an error for each"""

    def __init__(s, D):
        s.D = D
        s.M = [(a, b, n - a - b) for n in range(D + 1) for a in range(n, -1, -1) for b in range(n - a, -1, -1)]
        s.IX = {m: i for i, m in enumerate(s.M)}
        s.N = len(s.M)
        p = [(i, j, s.IX[tuple(x + y for x, y in zip(a, b))]) for i, a in enumerate(s.M) for j, b in enumerate(s.M) if sum(a) + sum(b) <= D]
        s.P = [np.array(v) for v in zip(*p)]
        s.G = [np.array([i for i, m in enumerate(s.M) if sum(m) == d]) for d in range(D + 1)]

    def cv(s, x, y):
        return np.bincount(s.P[2], x[s.P[0]] * y[s.P[1]], s.N)

    def nd(s, x):
        a = np.abs(x)
        return np.array([a[g].sum() for g in s.G])

    def hi(s, x, y):
        t = np.cumsum(y[::-1])[::-1]
        return float(sum(x[i + 1] * t[s.D - i] for i in range(s.D)))

    def num(s, z):
        a, b = np.zeros(s.N), np.zeros(s.N)
        a[0], b[0] = z.real, z.imag
        return (a, b, 0., 0.)

    def poly(s, d, e=0.):
        a, b = np.zeros(s.N), np.zeros(s.N)
        for m, v in d.items():
            a[s.IX[m]] = v.real
            b[s.IX[m]] = v.imag
        return (a, b, e, e)

    def add(s, x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def sub(s, x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] + y[2], x[3] + y[3])

    def err(s, x, e):
        return (x[0], x[1], x[2] + e, x[3] + e)

    def mul(s, x, y):
        a, b, ea, eb = x
        c, d, ec, ed = y
        na, nb, nc, nd_ = s.nd(a), s.nd(b), s.nd(c), s.nd(d)
        A, B, C, E = na.sum(), nb.sum(), nc.sum(), nd_.sum()
        rn = 4 * s.N / U
        er = A * ec + C * ea + B * ed + E * eb + ea * ec + eb * ed + s.hi(na, nc) + s.hi(nb, nd_) + rn
        ei = A * ed + E * ea + B * ec + C * eb + ea * ed + eb * ec + s.hi(na, nd_) + s.hi(nb, nc) + rn
        return (s.cv(a, c) - s.cv(b, d), s.cv(a, d) + s.cv(b, c), er, ei)

    def horner(s, A, B, C, L):
        """the polynomial L at the three polynomials A, B, C"""
        zero = s.num(0j)

        def one(l):
            o = zero
            for c in reversed(l):
                o = s.add(s.num(complex(c[0] / U, c[1] / U)), s.mul(C, o))
            return o

        def two(l):
            o = zero
            for r in reversed(l):
                o = s.add(one(r), s.mul(B, o))
            return o
        o = zero
        for r in reversed(L):
            o = s.add(two(r), s.mul(A, o))
        return o

    def mag(s, x):
        return float(np.abs(x[0]).sum()) + x[2], float(np.abs(x[1]).sum()) + x[3]


K5 = Kit(5)
D = 8
MON = [(a, b, n - a - b) for n in range(D + 1) for a in range(n, -1, -1) for b in range(n - a, -1, -1)]
IX = {m: i for i, m in enumerate(MON)}
N = len(MON)
PI, PJ, PK = (np.array(v) for v in zip(*[(i, j, IX[tuple(x + y for x, y in zip(a, b))]) for i, a in enumerate(MON) for j, b in enumerate(MON) if sum(a) + sum(b) <= D]))


def cv(x, y):
    return np.bincount(PK, x[PI] * y[PJ], N)


def mu(x, y):
    a, b, c, d = x.real, x.imag, y.real, y.imag
    return cv(a, c) - cv(b, d) + 1j * (cv(a, d) + cv(b, c))


def cst(z):
    a = np.zeros(N, complex)
    a[0] = z
    return a


def unit(i):
    return tuple(1 if j == i else 0 for j in range(3))


def root(K, G, t):
    """lower bound of the cube root G, and its error against t"""
    lo = G[0][0] - np.abs(G[0][1:]).sum()
    if not lo > 0:
        return None
    r3 = K.mag(K.sub(K.mul(G, K.mul(G, G)), t))[0]
    return int(lo * U * (1 - 1e-9)), int(r3 / lo ** 2 * 1.03 * U) + (1 << 14)


def nine(LS, eps, n, sh, c):
    """nine pairs (polynomial, radius) over the cube c = (y0, k0, y1, k1, d, g); the model of the third of the thirteen numbers; None if the cube root fails"""
    K = K5
    y0, k0, y1, k1, d, g = c
    o_ = (0, 0, 0)
    C = K.poly({o_: d / U + 0j, unit(2): g / U + 0j})
    sc = 2. ** n
    s0, s1 = K.num(0j), K.num(0j)
    for a, b in reversed(sh or []):
        s0 = K.add(K.num(a / U + 0j), K.mul(C, s0))
        s1 = K.add(K.num(b / U + 0j), K.mul(C, s1))
    R0 = K.add(K.poly({o_: y0 / U + 0j, unit(0): k0 / U + 0j}), s0)
    R1 = K.add(K.poly({o_: y1 / U + 0j, unit(1): k1 / U + 0j}), s1)
    Y = (R0[0], R1[0], R0[2], R1[2])
    U0 = (R0[0] * sc, R0[1] * sc, R0[2] * sc, R0[3] * sc)
    U1 = (R1[0] * sc, R1[1] * sc, R1[2] * sc, R1[3] * sc)
    A = K.sub(K.mul(U0, U0), K.mul(U1, U1))
    p = K.mul(U0, U1)
    B = K.add(p, p)
    v = [K.err(K.horner(A, B, C, L), e / U) for L, e in zip(LS, eps)]
    N9 = [v[0], v[1], None, v[3], K.add(v[4], Y)] + [K.add(v[a], K.mul(v[a + 1], Y)) for a in (5, 7, 9, 11)]
    t = v[2][0] + 1j * v[2][1]
    T8 = np.zeros(N, complex)
    for m, x in zip(K.M, t):
        T8[IX[m]] = x
    t0 = T8[0].real
    if t0 <= 0:
        return None
    w = (T8 / t0).copy()
    w[0] = 0
    s = cst(1)
    cf = 1.
    wp = cst(1)
    for i in range(1, 8):
        cf *= (1 / 3 - i + 1) / i
        wp = mu(wp, w)
        s = s + cf * wp
    s = s * t0 ** (1 / 3)
    cs = {m: round(x.real * U) for m, x in zip(MON, s) if x != 0 and sum(m) <= 5 and round(x.real * U)}
    q = root(K, K.poly({m: x / U + 0j for m, x in cs.items()}), v[2])
    if q is None:
        return None
    o = []
    for i in range(9):
        if i == 2:
            o.append(({m: (x, 0) for m, x in cs.items()}, q[1] + 16))
            continue
        a, b, ea, eb = N9[i]
        pp = {m: (round(x * U), round(y * U)) for m, x, y in zip(K.M, a, b)}
        o.append(({m: x for m, x in pp.items() if x != (0, 0)}, int(max(ea, eb) * 1.03 * U) + (1 << 14)))
    return o, v[2]


def digits(d, ts, w=80):
    """one natural number with the signed digits of d on the monomials ts"""
    n = 0
    for i, m in enumerate(ts):
        n |= (d.get(m, 0) + (1 << (w - 1))) << (w * i)
    return '0x%x' % n


def list_text(o, dg):
    """the nine lists as they stand between the brackets of `ysOf 80 ts<dg> [ .. ]`"""
    ts = [m for m in K5.M if sum(m) <= dg]
    return ',\n  '.join('(%s, %s, %d)' % (digits({m: x[0] for m, x in p.items()}, ts), digits({m: x[1] for m, x in p.items()}, ts), r) for p, r in o)


def raw(o, t):
    """the nine numbers cut to degree 4, as the program of the other leaf reads them"""
    K = K5
    G4 = {m: x for m, x in o[2][0].items() if sum(m) <= 4}
    q = root(K, K.poly({m: x[0] / U + 0j for m, x in G4.items()}), t)
    if q is None:
        return None
    r = []
    for i, (p, e) in enumerate(o):
        if i == 2:
            p, e = G4, q[1] + 16
        r.append([[[list(m), x[0]] for m, x in p.items() if x[0]], [[list(m), x[1]] for m, x in p.items() if x[1]], e])
    return r
