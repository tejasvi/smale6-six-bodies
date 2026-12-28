"""The tests on one small box, and the search for a tree of boxes.  Each test gives the answer of the Boolean of the same name in Lean, bit for bit.

The masses m1, m2, m3 and |m5| of the block are, up to scale, r, 1, 1 + r t and |m| (kind L: r |m|); m is the mass that the equations leave open, a complex number that is known on the box.
A box passes if on all of it
  - m is not a real number, or
  - the size inequalities between the masses and the energy of the block hold (these two cases together are the size set F2HD.SizeSet of README.md), or
  - (H, G, W, P) a number that belongs to the energy of a block, and that is real for real masses, is not real.
F, L (PMH1T0K.KD.numT, KDR.numR): the first two tests, share 2528 / 10000 of the last mass; for L the factor r is divided out of the inequality, which is an equality at r = 0
H, G (KDP.numH, KDH2): kind L, sizes without division by the cube of a small distance, or phase
N    (KDN.numN): kind F, share 593 / 1000 of the last mass, with a condition that keeps the third parameter small
W, P (KDW.numW): kind F, share 593 / 1000, or phase
H, N, W are for single families, G and P for pairs."""
import math
import forms as K
from forms import ONE, TWO, HALF, T64, add, sub, mul, neg, inv, mag, sre, sim, reF, imF, plus

P10, P20, P30, P40 = 1 << 10, 1 << 20, 1 << 30, 1 << 40
SHARE = {'F': (7472, 2528), 'L': (7472, 2528), 'N': (407, 593), 'W': (407, 593), 'P': (407, 593)}
sq2 = lambda x, y: x * x + y * y


def sqrt_up(n):
    s = 1 << ((n.bit_length() - 1 if n else 0) // 2 + 1)
    for _ in range(6):
        s = (s + n // s) // 2 + 1
    return s if n <= s * s else n + 1


class Cells:
    """the size inequality on rectangles (mass, r), scale 2^30 and 2^40; halved up to six times"""
    def __init__(s, om, xi, Y, al, l3, h3, share):
        s.om, s.xi, s.Y, s.al, s.l3, s.h3, s.share = om, xi, Y, al, l3, h3, share

    def W2(s, t):
        x, y = t * s.om[0], t * s.om[1]
        return max(sq2(s.l3 * P40 + x, y), sq2(s.h3 * P40 + x, y))

    def G2(s, u, v, t):
        x, y = t * s.xi[0] + u, t * s.xi[1] + v
        return max(sq2((P30 + s.l3) * P40 + x, y), sq2((P30 + s.h3) * P40 + x, y))

    def cell(s, sg, a, b, p, q):
        if b * s.share[0] > s.share[1] * (P30 + p + s.l3):
            return False
        L = (P30 + s.l3) * P30 + min(p * s.al, q * s.al)
        if L <= 0:
            return False
        W = sqrt_up(max(s.W2(p), s.W2(q))) + q * s.om[2]
        ga, gb = sg * a * P10, sg * b * P10
        ua, va, ub, vb = ga * s.Y[0], ga * s.Y[1], gb * s.Y[0], gb * s.Y[1]
        G = sqrt_up(max(s.G2(ua, va, p), s.G2(ua, va, q), s.G2(ub, vb, p), s.G2(ub, vb, q))) + q * s.xi[2] + b * P10 * s.Y[2]
        R = (p + s.l3) * P30 + p * s.l3 + (P30 + p + s.l3) * a
        return (P30 + q + s.h3 + b) * W ** 3 * G ** 2 < (R * L) ** 3 * P20

    def auto(s, sg, n, a, b, p, q):
        s.n += 1
        if s.cell(sg, a, b, p, q):
            return True
        if n == 0 or s.n > 40:
            return False
        if max(q - p, 0) <= max(b - a, 0):
            m = (a + b) // 2
            return s.auto(sg, n - 1, a, m, p, q) and s.auto(sg, n - 1, m, b, p, q)
        m = (p + q) // 2
        return s.auto(sg, n - 1, a, b, p, m) and s.auto(sg, n - 1, a, b, m, q)


def sizes(r, R3, az, om, xi, Y, mu, share):
    z = lambda f, n: (f[0][0] >> n, f[0][1] >> n, ((K.width(f) + f[5]) >> n) + 3)
    lo, hi = lambda x: max(0, x >> 34), lambda x: max(0, x >> 34) + 1
    o = Cells(z(om, 24), z(xi, 24), z(Y, 34), (az[0][0] - sre(az)) >> 34, lo(R3[0][0] - sre(R3)), hi(R3[0][0] + sre(R3)), share)
    c, s = mu[0][0], sre(mu)
    p, q = lo(r[0][0] - sre(r)), hi(r[0][0] + sre(r))
    o.n = 0
    if not (c + s <= 0 or o.auto(1, 6, lo(c - s), hi(c + s), p, q)):
        return False
    o.n = 0
    return 0 <= c - s or o.auto(-1, 6, lo(-c - s), hi(-c + s), p, q)


def signs(m):            # which signs the real part of m can have on the box
    c, s = m[0][0], sre(m)
    return [sg for sg in (True, False) if not (c + s <= 0 if sg else 0 <= c - s)]


def rmax(r): return max(0, r[0][0] + sre(r))
def J_of(r): return lambda f, g: add(add(f, g), mul(r, mul(f, g)))      # (1 + r f)(1 + r g) = 1 + r J(f, g)


def rho_of(r, t, q): return add(add(add(TWO, t), add(q, q)), mul(r, add(add(t, q), mul(t, q))))


def sizes_r(r, t, az, om, xm, m):
    """kind L: masses of the block r, 1, 1 + r t, r |m|; the inequality with the factor r divided out.  With 1 + r + R3 + mu = 2 (1 + r a1),
    |1 + r w| <= 1 + r A, |2 + r u|^2 = 4 (1 + r B), R = 1 + r rho, L = 2 (1 + r lam) it reads  J(a1, A, A, A, B) < J(rho, rho, rho, lam, lam, lam)."""
    J, rm = J_of(r), rmax(r)
    sq = lambda f: (mag(f) * mag(f) // T64 + 1) * rm // T64 + 1
    if (abs(m[0][0]) + sre(m)) * rm * 4 > T64 * T64:
        return False
    w, u = add(t, om), add(t, xm)
    A, B = plus(reF(w), sq(w) // 2 + 1), plus(reF(u), sq(u) // 4 + 1)
    lam = mul(HALF, add(t, reF(az)))
    A3, l3 = J(A, J(A, A)), J(lam, J(lam, lam))
    for sg in signs(m):
        q = reF(m) if sg else neg(reF(m))
        a1, rho = mul(HALF, add(add(ONE, t), q)), rho_of(r, t, q)
        D = sub(J(J(rho, J(rho, rho)), l3), J(J(a1, A3), B))
        if not D[0][0] - sre(D) > 0:
            return False
    return True


def phase_r(r, t, az, om, xm, m):
    """kind L: the energy of a block over its Hoelder bound, cubed, is (1 + r n) / (1 + r d); it is not a real number above 1"""
    J, rm, T = J_of(r), rmax(r), T64
    if rm * 100 > T or (abs(m[0][0]) + sre(m)) * rm * 100 > T * T or mag(t) * rm * 50 > T * T:
        return False
    w, hu, lam = add(t, om), mul(HALF, add(t, xm)), mul(HALF, add(t, az))
    w3, l3, u2 = J(w, J(w, w)), J(lam, J(lam, lam)), J(hu, hu)
    for sg in signs(m):
        q = reF(m) if sg else neg(reF(m))
        a1, rho = mul(HALF, add(add(ONE, t), q)), rho_of(r, t, q)
        n, d = J(a1, J(w3, u2)), J(J(rho, J(rho, rho)), l3)
        if mag(d) * rm * 8 > T * T:
            return False
        rn, im, rd, id_ = reF(n), imF(n), reF(d), imF(d)
        I, D = add(sub(im, id_), mul(r, sub(mul(im, rd), mul(rn, id_)))), sub(rn, rd)
        kap = max(0, D[0][0] + sre(D) + ((mag(n) * mag(n) // T + 1) * rm // T + 1) // 2 + 1)
        il = abs(I[0][0]) - sre(I)
        if not (0 < il and kap <= 8 * il and kap * rm * 50 <= T * T):
            return False
    return True


def near(heavy, r, v, A):
    """N, W, P: |r v| <= 35 / 1000, and the first unknown keeps away from the axis on which the class of the case would change"""
    rm, T2 = rmax(r), T64 * T64
    if rm * mag(v) * 1000 > 35 * T2:
        return False
    if heavy == '1':
        return 4 * (rm * mag(v)) * mag(A) + 2 * (rm * mag(A) * mag(A)) < (abs(A[0][1]) - sim(A)) * T2
    return sre(A) < abs(A[0][0])


def share_or_phase(r, R3, W3, X2, L, q):
    base = add(add(ONE, r), R3)
    s4 = add(add(add(r, R3), mul(r, R3)), mul(base, q))
    N, d = mul(add(base, q), mul(W3, X2)), mul(s4, L)
    D = mul(mul(d, d), d)
    c, e, a, b = reF(D), imF(D), reF(N), imF(N)
    X = sub(add(mul(c, c), mul(e, e)), add(mul(a, a), mul(b, b)))
    if not X[0][0] - sre(X) > 0:
        return False
    s = sub(mul(K.cst(593), base), mul(K.cst(407), q))
    if s[0][0] - sre(s) >= 0:
        return True
    I = sub(mul(b, c), mul(a, e))
    return sre(I) < abs(I[0][0])


def phase(r, R3, A2, az, E3, ee, d2q, d1c, m, Q, Z, e):
    """kind F, every mass: energy over Hoelder bound as a complex number, below 1 with share <= 593 / 1000 or not real"""
    q3 = mul(mul(Q, Q), Q)
    L = add(add(ONE, R3), mul(r, az))
    W = add(R3, sub(mul(r, mul(R3, az)), mul(mul(L, d2q), sub(mul(r, az), mul(r, inv(ee))))))
    X = add(L, mul(sub(add(mul(mul(sub(ONE, az), add(A2, r)), d1c), mul(L, q3)), mul(mul(add(add(A2, r), R3), mul(mul(e, e), e)), mul(mul(Z, Z), Z))), inv(mul(E3, q3))))
    W3, X2 = mul(mul(W, W), W), mul(X, X)
    return all(share_or_phase(r, R3, W3, X2, L, reF(m) if sg else neg(reF(m))) for sg in signs(m))


def point(test, c, par, A, e, S, P, Q, Z):
    """one family on one small box.  Unknowns a, E, S, P, Q, Z of the kind F; of the kind L e = p E: then E^3 - 1 = (e^3 - r) / r and the mass is r m."""
    p0, p1, p2 = par
    if c['kind'] == 'F':
        r = p0
        E3 = sub(mul(mul(e, e), e), ONE)
    else:
        r = mul(p0, mul(p0, p0))
        E3 = sub(mul(mul(e, e), e), r)
    d1, d2, d3 = mul(e, P), mul(S, Q), mul(e, mul(S, Z))
    R3 = add(ONE, mul(r, p1))
    A2 = mul(A, A)
    az = inv(A2)
    d2q = mul(d2, d2)
    d2c = mul(d2q, d2)
    d1c = mul(mul(d1, d1), d1)
    d3c = mul(mul(d3, d3), d3)
    t = add(d2c, mul(sub(A2, ONE), d1c))
    TT = add(sub(add(t, mul(R3, d2c)), mul(add(A2, add(r, R3)), d3c)), mul(r, mul(az, t)))
    m = mul(TT, inv(E3))
    mu = m if c['kind'] == 'F' else mul(r, m)
    if sim(m) < abs(m[0][1]):
        return True                                                     # the mass is not real
    if test in 'NWP' and not near(c['heavy'], r, p2, A):
        return False
    omega = lambda ez: sub(mul(R3, az), mul(mul(add(add(ONE, R3), mul(r, az)), d2q), sub(az, ez)))
    if test in 'HG':
        om = omega(mul(mul(p0, p0), inv(mul(e, e))))
        q3, z3, e3, Ar = mul(mul(Q, Q), Q), mul(mul(Z, Z), Z), mul(mul(e, e), e), add(A2, r)
        k = sub(add(mul(mul(sub(ONE, az), Ar), d1c), mul(add(add(ONE, R3), mul(r, az)), q3)), mul(mul(add(Ar, R3), e3), z3))
        xm = add(az, mul(k, inv(mul(E3, q3))))
        return sizes_r(r, p1, az, om, xm, m) or phase_r(r, p1, az, om, xm, m)

    def by_sizes():
        Y = inv(d2c)
        xi = add(az, mul(sub(ONE, az), mul(d1c, Y)))
        om = omega(inv(mul(e, e)) if c['kind'] == 'F' else mul(mul(p0, p0), inv(mul(e, e))))
        if c['kind'] == 'L' and sizes_r(r, p1, az, om, add(az, mul(add(mul(sub(ONE, az), d1c), m), Y)), m):
            return True
        return sizes(r, R3, az, om, xi, Y, mu, SHARE[test])
    if test in 'FLN':
        return by_sizes()
    try:
        if by_sizes():
            return True
    except (K.Fail, ZeroDivisionError):
        pass
    return phase(r, R3, A2, az, E3, mul(e, e), d2q, d1c, m, Q, Z, e)


def leaf(test, c, par, u):
    """the leaf of the tree if the box passes: (0, 0, 0) for a single family.  A pair hangs on a square root h of the third unknown H:
    (1, x, y): the two roots beside + and - (x + i y); (0, x, 0): all h with |h| <= x."""
    if not c['pair']:
        try:
            return ('l', 0, 0, 0) if point(test, c, par, *u) else None
        except (K.Fail, ZeroDivisionError):
            return None
    both = lambda h: point(test, c, par, u[0], add(u[1], h), add(u[3], mul(u[4], h)), add(u[5], mul(u[6], h)), add(u[7], mul(u[8], h)), add(u[9], mul(u[10], h)))
    t = K.csqrt(u[2][0])
    if t != (0, 0):
        try:
            T = K.root(u[2], t)
            lw = K.low(T)
            if lw > 0:
                rad = mag(sub(u[2], mul(T, T))) * T64 // lw + 1
                if both(K.disc(T, rad)) and both(K.disc(neg(T), rad)):
                    return 'l', 1, t[0], t[1]
        except (K.Fail, ZeroDivisionError):
            pass
    x = math.isqrt(mag(u[2]) * T64) + 1
    try:
        if both(K.disc(K.ZERO, x)):
            return 'l', 0, x, 0
    except (K.Fail, ZeroDivisionError):
        pass
    return None


def search(test, c, P, depth=40, most=6000):
    """the tree of boxes: a box that does not pass is halved in the direction in which the unknowns change most (this choice, and only this,
    is made with ordinary floating point numbers: the quotients of whole numbers are rounded in the same way on every machine).
    Returns (tree, number of small boxes), or None if a box stays open."""
    n = [0, 0]

    def rec(B, d):
        n[0] += 1
        par, u = K.forms(c, P, B)
        w = leaf(test, c, par, u)
        if w:
            n[1] += 1
            return w
        if d >= depth or n[0] > most:
            raise K.Fail('open box')
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]
        a = max(range(3), key=lambda i: v[i])
        x, y = K.halves(B, a)
        return 'n', a, rec(x, d + 1), rec(y, d + 1)
    try:
        return rec(K.FULL, 0), n[1]
    except K.Fail:
        return None
