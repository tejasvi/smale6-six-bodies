# disc_search.py : the search over discs behind the heavy leaves, in whole numbers.
# A disc is (re, im, r): centre and radius in units of 2^-96.  Every function here is the Lean definition of the same name (modules RefA2cenL1.ID, Kit2, Kit3,
# RootRef3, Prog2, Prog3, RefA2G1.ProgG3, RefA2D1.Inv.ProgV1, ProgV2), so the states come out as the kernel computes them.  No floating point, no package.
from math import isqrt

B = 96
SC = 1 << B
SQ = SC * SC
HALF = SC >> 1
A3 = 68613601432514898801242805944          # floor(sqrt(3) 2^95)
MAXP = 8192
ONE = (SC, 0, 0)


def q_up(n, d): return (n * SC + d - 1) // d
def q_dn(n, d): return n * SC // d


Q7, QONE, QR01 = q_up(7, 1), q_dn(1, 1), q_dn(2732, 10000)


def div(a, b):                               # the quotient of Lean for whole numbers: rounded down for b > 0, 0 for b = 0
    return a // b if b > 0 else (0 if b == 0 else -(a // -b))


def bound(x):                                # l1n: an upper bound of the length of the centre
    a, b = x[0], x[1]
    n = a * a + b * b
    if a < 0: a = -a
    if b < 0: b = -b
    if a < b: a, b = b, a
    m = a + 41422 * b // 100000 + 1
    return (m + (n + m - 1) // m + 1) >> 1


def rough(a, b):                             # l1 of the centre (a, b)
    if a < 0: a = -a
    if b < 0: b = -b
    if a < b: a, b = b, a
    return a + 41422 * b // 100000 + 1


def add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def sub(x, y): return (x[0] - y[0], x[1] - y[1], x[2] + y[2])


def mul(x, y):                               # dmul3
    a, b, r = x
    c, d, s = y
    return ((a * c - b * d) >> B, (a * d + b * c) >> B, ((bound(x) * s + bound(y) * r + r * s) >> B) + 3)


def scale(x, n, d):                          # dsc: x n / d
    return (x[0] * n // d, x[1] * n // d, x[2] * abs(n) // d + 3)


def inv_ok(x): return 0 <= x[2] and x[2] * x[2] < x[0] * x[0] + x[1] * x[1]


def inv(x):                                  # dinv3
    a, b, r = x
    n = a * a + b * b - r * r
    return (SQ * a // n, -(SQ * b) // n, SQ * r // n + 3)


def all_gt(x, q):
    r = x[2]
    return 0 <= q and 0 <= r and (q + r) * (q + r) < x[0] * x[0] + x[1] * x[1]


def all_lt(x, q):
    r = x[2]
    return 0 <= r <= q and x[0] * x[0] + x[1] * x[1] < (q - r) * (q - r)


def apart(x, y):                             # disjE
    a, b, r = x[0] - y[0], x[1] - y[1], x[2] + y[2]
    return 0 <= x[2] and 0 <= y[2] and r * r < a * a + b * b


def smaller(x, y):
    if apart(x, y): return None
    return x if x[2] <= y[2] else y


def root2(x):                                # psqrt: the square root of the centre
    a, b = x[0], x[1]
    n = isqrt(a * a + b * b)
    u, v = isqrt(((n + a) >> 1) << B), isqrt(((n - a) >> 1) << B)
    return (u, -v if b < 0 else v)


def low(a, b):                               # linfn of the centre (a, b): a lower bound of its length
    return (a * a + b * b) // bound((a, b))


def low1(a, b):                              # linf: the older lower bound
    a, b = abs(a), abs(b)
    return max(a, b, 70710 * (a + b) // 100000)


def root2_radius(Y, a, b, low=low):          # sqROK3 and r1Sq3 (with low1: sqROK and r1Sq): the radius of the root, or None
    e = rough(((a * a - b * b) >> B) - Y[0], ((2 * a * b) >> B) - Y[1]) + 3 + Y[2]
    L = low(a, b)
    f = e << B
    r = L - isqrt(max(0, L * L - f))
    if 0 <= e and f <= L * L and 0 <= r <= L and f <= r * (2 * L - r): return r
    return None


def cand_p(R):                               # candPK: 1 / s^3 with s^2 = R; the other candidate is its negative
    a, b = root2(R)
    r = root2_radius(R, a, b)
    if r is None: return None
    s = (a, b, r)
    if not inv_ok(s): return None
    q = inv(s)
    return mul(mul(q, q), q)


EX, BR, OK = 0, 1, 2


def upd_p(R, P, dec):                        # updPK
    T = cand_p(R)
    if T is None: return (OK, P, dec)
    N = (-T[0], -T[1], T[2])
    m0, m1, sep = not apart(T, P), not apart(N, P), apart(T, N)
    if not m0 and not m1: return (EX,)
    if m0 and m1: return (BR, T, N) if not dec and sep else (OK, P, dec)
    c = T if m0 else N
    if not dec and sep: return (OK, c, True)
    q = c if c[2] <= P[2] else P             # c meets P here
    return (OK, q, dec)


def newton3(y, n, a, b):                     # cbrtNewton: n steps for a cube root of the centre of y
    c, d = y[0], y[1]
    for _ in range(n):
        p, q = (a * a - b * b) >> B, (2 * a * b) >> B
        m = p * p + q * q
        u, v = div(SQ * p, m), div(-(SQ * q), m)      # dinvE; the radius is dropped
        a, b = (2 * a + ((c * u - d * v) >> B)) // 3, (2 * b + ((c * v + d * u) >> B)) // 3
    return a, b


def cand_c(Y, a, b, low=low):                # candCK (with low1: candC): the three cube roots of Y near the approximation (a, b)
    p, q = (a * a - b * b) >> B, (2 * a * b) >> B
    e = rough(((p * a - q * b) >> B) - Y[0], ((p * b + q * a) >> B) - Y[1]) + ((rough(a, b) * 3) >> B) + 3 + Y[2]
    L = 1732 * low(a, b) // 1000
    f = e * SQ
    r = 0
    for _ in range(4): r = div(f, (L - r) * (L - r)) + 1
    r = r + r // 1024 + 1
    if not (0 <= e and 0 <= r and 3 * r <= L and 27 * f <= L * L * L and f <= r * (L - r) * (L - r)): return None
    s = r + ((rough(a, b) * 2) >> B) + 3
    h = -HALF
    return ((a, b, r + 3), ((a * h - b * A3) >> B, (a * A3 + b * h) >> B, s), ((a * h + b * A3) >> B, (b * h - a * A3) >> B, s))


KEEP = 1


def pick3(c, P):                             # EX, KEEP or the disc
    m = [x for x in c if not apart(x, P)]
    if not m: return EX
    if len(m) > 1: return KEEP
    return m[0] if m[0][2] <= P[2] else P


def w_pick(y, w):                            # wPickK
    a, b = newton3(y, 3, SC, 0)
    c = cand_c(y, a, b)
    if c is None or not all(map(inv_ok, c)): return KEEP
    return pick3([inv(x) for x in c], w)


def r_pick(y, R):                            # rPickK
    a, b = newton3(y, 3, SC, 0)
    c = cand_c(y, a, b)
    if c is None or not all(map(inv_ok, c)): return KEEP
    c = [inv(x) for x in c]
    return pick3([mul(x, x) for x in c], R)


# the classes gQ1, gQ0a and gQ0b6: ma, mb, then n / d for: bound of |mu|, eb, radii of R12 / R13 and of w, least |mu|, ea, emin, least and largest P02 / P03, least and largest R02 / R03,
# d23, largest Lam w^2, start radius of P02 / P03, least P01, least Lam w^2, least and largest Lam w^2 mu^2
CLASSES = {
    'Q1': (4, 1, (1, 4), (3, 10), (275864, 10**6), (10222, 10**6), (1, 40), (171, 100), (1, 5), (2, 25), (49, 20), (5502, 10**4), (53861, 10**4), (3, 100), (4624, 1), (49, 20),
           (1, 100), (4356, 25), (16, 25), (25, 1)),
    'Q0a': (1, 4, (45, 100), (21, 200), (77257, 10**6), (4205, 10**6), (62, 1000), (13, 5), (1, 5), (1, 20), (69, 20), (4379, 10**4), (73681, 10**4), (1, 80), (1600, 1), (69, 20),
            (1, 25), (64, 1), (64, 100), (6084, 100)),
    'Q0b6': (1, 4, (6, 10), (51, 1000), (35616, 10**6), (669, 10**6), (24, 100), (3, 8), (1, 5), (3, 5), (36, 25), (7841, 10**4), (140573, 10**5), (1, 500), (400, 1), (36, 25),
             (3, 2), (441, 4), (28224, 2500), (81, 1)),
}


class Setting:                               # a class and the pattern k12, k13 of the cube roots of 1
    def __init__(g, name, k12, k13):
        g.ma, g.mb, mub, eb, rho, rw, mulo, ea, emin, pmin, pmax, rlo, rhi, d23, lw, pb, p01, lwmin, lbmin, lbmax = CLASSES[name]
        g.hn, g.hd = mub
        g.mub, g.eb, g.ea, g.pmax, g.rhi, g.d23, g.lw, g.lb, g.pb = (q_up(*x) for x in (mub, eb, ea, pmax, rhi, d23, lw, lbmax, pb))
        g.mulo, g.emin, g.pmin, g.rlo, g.p01min, g.lwmin, g.lbmin = (q_dn(*x) for x in (mulo, emin, pmin, rlo, p01, lwmin, lbmin))
        rho = q_up(*rho)
        def start(k): return ((SC, 0) if k == 0 else (-HALF, A3 if k == 1 else -A3)), (0 if k == 0 else 2)
        def dm(k):                           # dmul (omD k) (1, radius rho), with the rough bound
            (a, b), r = start(k)
            return (a, b, ((rough(a, b) * rho + rough(SC, 0) * r + r * rho) >> B) + 3)
        g.first = ((0, 0, g.mub), dm(k12), dm(k13), (SC, 0, q_up(*rw)))

    def domain(g, p01):                      # GC3.dom0
        return g.first + ((0, 0, p01), (0, 0, g.pb), (0, 0, g.pb), False, False, False)


# a domain: (mu, R12, R13, w, P0, P1, P2, d0, d1, d2)

def hat(X, mu, x1, t, w):                    # hatDK: S0, S2, S3, R01, R02, R03
    m1 = add(ONE, mu)
    S2 = scale(sub(mul(mu, sub(x1, X)), mul(m1, sub(w, X))), 1, 2)
    S3 = scale(add(X, mul(mu, x1)), 1, 2)
    mt = mul(mul(mu, mu), t)
    xw, xx = sub(X, w), sub(X, x1)
    return (scale(w, 1, 2), S2, S3, add(mul(xx, xx), mul(mul(m1, m1), t)), add(mul(X, X), mt), add(mul(xw, xw), mt))


def mu_form(g, mu, num, den):                # muUpdL
    if inv_ok(den):
        m = mul(num, inv(den))
        if all_gt(m, g.mub) or all_lt(m, g.mulo): return None
        return smaller(mu, m)
    if all_gt(num, (g.hn * (rough(den[0], den[1]) + den[2]) + g.hd - 1) // g.hd): return None
    return mu


def mu_upd(g, mu, a, b, c, w, h):            # muUpdG
    m = mu_form(g, mu, scale(mul(a, h[1]), 25 * g.mb, 4224), mul(b, w))
    return None if m is None else mu_form(g, m, scale(mul(a, h[2]), -3 * g.mb, 512), mul(c, w))


def w_upd(g, w, b, h):                       # wUpdG
    if not inv_ok(h[0]): return w
    d = mul(scale(mul(b, h[2]), -3 * g.ma, 1024), inv(h[0]))
    if all_gt(d, g.d23): return None
    if not all_lt(d, QONE): return w
    p = w_pick(add(ONE, d), w)
    return None if p == EX else w if p == KEEP else p


def x1_of(R12, R13, w, iw): return scale(mul(add(sub(R12, R13), mul(w, w)), iw), 1, 2)


def l_upd(g, w, R12, R13, x1, t, a, b, c, h, nw):       # lUpdG: R12, R13, x1, t
    same = (R12, R13, x1, t)
    if not inv_ok(w): return same
    iw = inv(w)
    d12, d13 = scale(mul(mul(a, h[1]), iw), 25 * g.ma, 4224), scale(mul(mul(a, h[2]), iw), -3 * g.ma, 512)
    if all_gt(d12, g.eb) or all_gt(d13, g.eb): return None
    if all_lt(b, g.emin) and all_lt(c, g.emin) and all_lt(d12, g.emin) and all_lt(d13, g.emin): return None
    if not (all_lt(d12, QONE) and all_lt(d13, QONE)): return same
    p, q = r_pick(add(ONE, d12), R12), r_pick(add(ONE, d13), R13)
    if p == EX or q == EX: return None
    if p == KEEP: p = R12
    if q == KEEP: q = R13
    if not inv_ok(nw): return (p, q, x1, t)
    nx = x1_of(p, q, nw, inv(nw))
    nx1, nt = smaller(x1, nx), smaller(t, sub(p, mul(nx, nx)))
    return None if nx1 is None or nt is None else (p, q, nx1, nt)


def p_inv(P, num, mu, w):                    # pInv
    m = mul(mu, w)
    return smaller(P, add(ONE, mul(num, inv(m)))) if inv_ok(m) else P


def r_of_p(P, R):                            # rOfP
    if not inv_ok(P): return KEEP
    q = inv(P)
    Y = mul(q, q)
    a, b = newton3(Y, 8, SC, 0)
    c = cand_c(Y, a, b, low1)
    return KEEP if c is None else pick3(c, R)


def mu_of_r(mu, R, Q, t):                    # muOfR
    if not inv_ok(t): return mu
    Z = mul(sub(R, Q), inv(t))
    a, b = root2(Z)
    r = root2_radius(Z, a, b, low1)
    if r is None: return mu
    s0, s1 = (a, b, r), (-a, -b, r)
    m0, m1 = not apart(s0, mu), not apart(s1, mu)
    if not m0 and not m1: return None
    if m0 and m1: return mu
    return smaller(mu, s0 if m0 else s1)


def step(g, inverse, X, dm, x1, t):          # passG / passInv: (EX,), (BR, domains) or (OK, domain, x1, t, stop)
    mu, R12, R13, w, P0, P1, P2, d0, d1, d2 = dm
    if all_gt(mu, g.mub) or all_lt(mu, g.mulo): return (EX,)
    h = hat(X, mu, x1, t, w)
    if all_gt(h[4], g.rhi) or all_lt(h[4], g.rlo) or all_gt(h[5], g.rhi) or all_lt(h[5], g.rlo) or all_lt(h[3], QR01): return (EX,)
    u = (upd_p(h[3], P0, d0), upd_p(h[4], P1, d1), upd_p(h[5], P2, d2))
    if u[0][0] == EX or u[1][0] == EX or u[2][0] == EX: return (EX,)
    if u[0][0] == BR or u[1][0] == BR or u[2][0] == BR:
        o = [[(v[1], True), (v[2], True)] if v[0] == BR else [(v[1], v[2])] for v in u]
        return (BR, [(mu, R12, R13, w, a[0], b[0], c[0], a[1], b[1], c[1]) for a in o[0] for b in o[1] for c in o[2]])
    (_, P0, d0), (_, P1, d1), (_, P2, d2) = u
    if all_lt(P1, g.pmin) or all_lt(P2, g.pmin) or all_gt(P1, g.pmax) or all_gt(P2, g.pmax) or all_gt(P0, Q7) or all_lt(P0, g.p01min): return (EX,)
    if all_gt(sub(P1, ONE), g.ea) or all_gt(sub(P2, ONE), g.ea): return (EX,)
    m, a = mu, sub(P0, ONE)
    if inverse:
        P1 = p_inv(P1, scale(mul(a, h[1]), 25 * g.mb, 4224), mu, w)
        P2 = p_inv(P2, scale(mul(a, h[2]), -3 * g.mb, 512), mu, w)
        if P1 is None or P2 is None: return (EX,)
        r2, r3 = r_of_p(P1, h[4]), r_of_p(P2, h[5])
        if r2 == EX or r3 == EX: return (EX,)
        m = mu_of_r(mu, h[4] if r2 == KEEP else r2, mul(X, X), t)
        if m is None: return (EX,)
        y = sub(X, w)
        m = mu_of_r(m, h[5] if r3 == KEEP else r3, mul(y, y), t)
        if m is None: return (EX,)
    b, c = sub(P1, ONE), sub(P2, ONE)
    if all_gt(sub(mul(h[1], sub(ONE, P2)), scale(mul(b, h[2]), 99, 100)), 0): return (EX,)
    nm = mu_upd(g, m, a, b, c, w, h)
    if nm is None: return (EX,)
    nw = w_upd(g, w, b, h)
    if nw is None: return (EX,)
    l = l_upd(g, w, R12, R13, x1, t, a, b, c, h, nw)
    if l is None: return (EX,)
    old, new = mu[2] + x1[2] + t[2] + w[2], nm[2] + l[2][2] + l[3][2] + nw[2]
    return (OK, (nm, l[0], l[1], nw, P0, P1, P2, d0, d1, d2), l[2], l[3], 995 * old < 1000 * new)


def box_out(g, x0, mu, x1, t, w, L):         # boxExclG
    if all_gt(mu, g.mub) or all_lt(mu, g.mulo): return True
    m1 = add(ONE, mu)
    S0, S1 = scale(w, 1, 2), scale(mul(w, mu), -1, 2)
    S2 = scale(sub(mul(mu, sub(x1, x0)), mul(m1, sub(w, x0))), 1, 2)
    S3 = scale(add(x0, mul(mu, x1)), 1, 2)
    mt = mul(mul(mu, mu), t)
    a01, a03, a13 = sub(x0, x1), sub(x0, w), sub(x1, w)
    R0, R1, R2 = add(mul(a01, a01), mul(mul(m1, m1), t)), add(mul(x0, x0), mt), add(mul(a03, a03), mt)
    R3, R4, R5 = add(mul(x1, x1), t), add(mul(a13, a13), t), mul(w, w)
    if all_gt(R1, g.rhi) or all_lt(R1, g.rlo) or all_gt(R2, g.rhi) or all_lt(R2, g.rlo) or all_lt(R0, QR01): return True
    ma, mb = g.ma, g.mb
    p = [scale(mul(L, mul(S0, S1)), -1, ma * mb), scale(mul(L, mul(S0, S2)), 25, 8448 * ma), scale(mul(L, mul(S0, S3)), -3, 1024 * ma),
         scale(mul(L, mul(S1, S2)), -25, 8448 * mb), scale(mul(L, mul(S1, S3)), 3, 1024 * mb), scale(mul(L, mul(S2, S3)), -75, 8650752)]
    for q, R in zip(p, (R0, R1, R2, R3, R4, R5)):
        o = add(ONE, q)
        if all_gt(sub(mul(mul(o, o), mul(mul(R, R), R)), ONE), 0): return True
    if all_gt(p[3], g.eb) or all_gt(p[4], g.eb) or all_gt(p[5], g.d23) or all_gt(p[1], g.ea) or all_gt(p[2], g.ea): return True
    if all_lt(p[1], g.emin) and all_lt(p[2], g.emin) and all_lt(p[3], g.emin) and all_lt(p[4], g.emin): return True
    P0, P1, P2 = add(ONE, p[0]), add(ONE, p[1]), add(ONE, p[2])
    if all_gt(P0, Q7) or all_lt(P0, g.p01min) or all_gt(P1, g.pmax) or all_lt(P1, g.pmin) or all_gt(P2, g.pmax) or all_lt(P2, g.pmin): return True
    return lam_out(g, L, w, mu)


def lam_out(g, L, w, mu):                    # lamExcl
    A = mul(mul(L, w), w)
    C = mul(A, mul(mu, mu))
    return all_gt(A, g.lw) or all_lt(A, g.lwmin) or all_lt(C, g.lbmin) or all_gt(C, g.lb)


def finish(g, X, dm, x1, t):                 # finishG: None (no zero here) or the piece (domain, x1, t, Lam)
    mu, R12, R13, w, P0, P1, P2 = dm[:7]
    h = hat(X, mu, x1, t, w)
    b = sub(P1, ONE)
    if all_gt(sub(mul(h[1], sub(ONE, P2)), scale(mul(b, h[2]), 99, 100)), 0): return None
    L = None
    for num, den in ((lambda: scale(b, 8448 * g.ma, 25), lambda: mul(h[0], h[1])),
                     (lambda: scale(sub(P0, ONE), -(g.ma * g.mb), 1), lambda: mul(h[0], scale(mul(w, mu), -1, 2))),
                     (lambda: scale(sub(P2, ONE), -1024 * g.ma, 3), lambda: mul(h[0], h[2]))):
        d = den()
        if inv_ok(d):
            c = mul(num(), inv(d))
            L = c if L is None else smaller(L, c)
            if L is None: return None
    if L is not None and (lam_out(g, L, w, mu) or box_out(g, X, mu, x1, t, w, L)): return None
    return (dm, x1, t, L)


def run(g, inverse, X, dm):                  # runG / runInv: (EX,), (BR, domains), (OK, piece) or None (no start)
    w = dm[3]
    if not inv_ok(w): return None
    x1 = x1_of(dm[1], dm[2], w, inv(w))
    t = sub(dm[1], mul(x1, x1))
    for _ in range(60):
        s = step(g, inverse, X, dm, x1, t)
        if s[0] != OK: return s
        _, dm, x1, t, stop = s
        if stop: break
    p = finish(g, X, dm, x1, t)
    return (EX,) if p is None else (OK, p)


def split4(a, k):                            # one of four discs that cover the disc a
    h, r = a[2] // 2, a[2] * 70711 // 100000 + 2
    return (a[0] + (h if k & 2 else -h), a[1] + (h if k & 1 else -h), r)


def split(p, k, mt):                         # splitX with threshold mt (0: splitPiece, 40: splitP)
    d, x1, t, _ = p
    mu, R12, R13 = d[0], d[1], d[2]
    if not d[7] and SC < d[4][2] and 1000 * mu[2] < mt * SC: return d[:4] + (split4(d[4], k),) + d[5:]
    if x1[2] * 100 <= mu[2] * 200 and t[2] * 50 <= mu[2] * 200: return (split4(mu, k),) + d[1:]
    if R13[2] <= R12[2]: return d[:1] + (split4(R12, k),) + d[2:]
    return d[:2] + (split4(R13, k),) + d[3:]


class Search:                                # the loop: queue front, new ones back (in the order in which they came), counters, kept pieces
    def __init__(s, g, inverse, mt, X, on, num, den, limit, p01):
        s.g, s.inverse, s.mt, s.X, s.on, s.num, s.den, s.limit = g, inverse, mt, X, on, num, den, limit
        s.front, s.at, s.back, s.runs, s.qt, s.qlen, s.kept, s.steps, s.end = [g.domain(p01)], 0, [], 0, 1, 1, [], 0, False

    def go(s, n):                            # n steps, or until the end (s.end); a stop without a result raises an error
        for _ in range(n):
            s.steps += 1
            if s.at == len(s.front):
                if not s.back: s.end = True; return
                s.front, s.at, s.back = s.back, 0, []
                continue
            d = s.front[s.at]; s.at += 1; s.runs += 1; s.qlen = max(0, s.qlen - 1)
            r = run(s.g, s.inverse, s.X, d)
            if r is None: raise ValueError('no start')
            if r[0] == EX: continue
            if r[0] == BR: new = r[1]
            else:
                p = r[1]
                big = max(p[0][0][2] * 200, p[1][2] * 100, p[2][2] * 50)
                if s.on and s.num * SC < s.den * big and s.runs + s.qlen + 4 <= s.limit and s.qt + 4 <= MAXP: new = [split(p, k, s.mt) for k in range(4)]
                elif MAXP <= len(s.kept): raise ValueError('too many pieces')
                else: s.kept.append(p); continue
            if MAXP < s.qt + len(new): raise ValueError('queue too long')
            s.back += new; s.qt += len(new); s.qlen += len(new)


def cell(i, j, path):                        # cellXG: the disc round the square with this path below the root square (i, j)
    h = 3 * SC // 16
    a, b = (2 * i - 15) * h, (2 * j - 15) * h
    for k in path:
        h, e = h // 2, h // 2
        a += e if k & 2 else -e
        b += e if k & 1 else -e
    return (a, b, h * 141422 // 100000 + 1)


# ---------------------------------------------------------------- the same things as Lean text

def tz(x): return '(Int.neg (Int.ofNat %d))' % -x if x < 0 else '(Int.ofNat %d)' % x
def td(d): return '(DI.mk %s %s %s)' % (tz(d[0]), tz(d[1]), tz(d[2]))
def tb(b): return 'true' if b else 'false'
def tm(d): return '(Dom.mk %s %s %s %s)' % (' '.join(map(td, d[:7])), tb(d[7]), tb(d[8]), tb(d[9]))
def tp(p): return '(Piece.mk %s %s %s %s)' % (tm(p[0]), td(p[1]), td(p[2]), 'none' if p[3] is None else '(some %s)' % td(p[3]))


def ts(s):                                   # the state of a search as a term
    return '(SLS.mk [%s] [%s] %d %d %d [%s])' % (', '.join(map(tm, s.front[s.at:])), ', '.join(map(tm, reversed(s.back))), s.runs, s.qt, s.qlen,
                                                 ', '.join(map(tp, reversed(s.kept))))
