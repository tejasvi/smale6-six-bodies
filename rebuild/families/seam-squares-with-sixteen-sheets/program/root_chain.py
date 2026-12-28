# root_chain.py: the Newton steps that close a leaf around a known solution (kind 3), whole numbers in units of 2^-P
#
# A Taylor form is ([a00, a10, a01, a20, a11, a02], error, size): a polynomial of degree 2 in (u, v) with |u| <= Ru, |v| <= Rv and a bound for
# the rest. Every product is rounded down and pays for it in the error; `size` bounds the polynomial.


def gadd(a, b): return (a[0] + b[0], a[1] + b[1])
def gsub(a, b): return (a[0] - b[0], a[1] - b[1])
def gz(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def n1(a): return abs(a[0]) + abs(a[1])


class Forms:
    def __init__(self, P, Ru, Rv, K, E, kappa, kappaE):
        self.P = P; self.up = (1 << P) - 1; u = lambda x, k: (x + (1 << k * P) - 1) >> k * P; self.K = K; self.E = E; self.kappa = (kappa, kappaE)
        self.w = (Ru, Rv, u(Ru * Ru, 1), u(Ru * Rv, 1), u(Rv * Rv, 1))
        self.w3 = (u(Ru ** 3, 2), u(Ru * Ru * Rv, 2), u(Ru * Rv * Rv, 2), u(Rv ** 3, 2), u(Ru ** 4, 3), u(Ru ** 3 * Rv, 3), u(Ru * Ru * Rv * Rv, 3), u(Ru * Rv ** 3, 3), u(Rv ** 4, 3))
        self.rounding = 2 + sum(self.m(c, w) for c, w in zip((4, 4, 6, 8, 6), self.w)); self.small = 2 + sum(self.m(2, w) for w in self.w)

    def m(self, c, w): return c * w + self.up >> self.P
    def g(self, a, b): x, y = gz(a, b); return (x >> self.P, y >> self.P)
    def form(self, a, e): return (a, e, n1(a[0]) + sum(self.m(n1(x), w) for x, w in zip(a[1:], self.w)))
    def add(self, p, q): return self.form([gadd(x, y) for x, y in zip(p[0], q[0])], p[1] + q[1])
    def sub(self, p, q): return self.form([gsub(x, y) for x, y in zip(p[0], q[0])], p[1] + q[1])
    def shift(self, p, x, y): return self.form([(p[0][0][0] + (x << self.P), p[0][0][1] + (y << self.P))] + p[0][1:], p[1])

    def mul(self, p, q):
        g = self.g; P = self.P; a00, a10, a01, a20, a11, a02 = p[0]; b00, b10, b01, b20, b11, b02 = q[0]
        c = [g(a00, b00), gadd(g(a00, b10), g(a10, b00)), gadd(g(a00, b01), g(a01, b00)), gadd(gadd(g(a00, b20), g(a10, b10)), g(a20, b00)),
             gadd(gadd(gadd(g(a00, b11), g(a10, b01)), g(a01, b10)), g(a11, b00)), gadd(gadd(g(a00, b02), g(a01, b01)), g(a02, b00))]
        r = lambda a, b: n1(gz(a, b))
        d = (r(a10, b20) + r(a20, b10), r(a20, b01) + r(a11, b10) + r(a10, b11) + r(a01, b20), r(a11, b01) + r(a02, b10) + r(a10, b02) + r(a01, b11), r(a01, b02) + r(a02, b01),
             r(a20, b20), r(a20, b11) + r(a11, b20), r(a20, b02) + r(a11, b11) + r(a02, b20), r(a11, b02) + r(a02, b11), r(a02, b02))
        e = sum(self.m((x >> P) + 1, w) for x, w in zip(d, self.w3)) + self.rounding + (p[2] * q[1] + q[2] * p[1] + p[1] * q[1] + self.up >> P)
        return self.form(c, e)

    def times(self, k, e, p): return self.form([self.g(k, x) for x in p[0]], (n1(k) * p[1] + e * p[2] + e * p[1] + self.up >> self.P) + self.small)
    def by(self, i, p): return self.times(self.K[i], self.E[i], p)
    def cube(self, x): return self.mul(self.mul(x, x), x)

    def newton(self, tc, rc):
        """the two equations F = 0 and G = 0 at (tc, rc): values, derivatives and rests, put together for one Newton step"""
        AL, BE, GA, DE, K1P, K2P, K1M, K2M, K3 = range(9); mul, add, sub, by = self.mul, self.add, self.sub, self.by; one = (1 << self.P, 0); o = (0, 0)
        t = self.form([tc, one, o, o, o, o], 0); r = self.form([rc, o, one, o, o, o], 0)
        t2 = mul(t, t); r2 = mul(r, r); t3 = mul(t2, t); r3 = mul(r2, r)
        Tp = self.cube(self.shift(t2, 0, -2)); Tm = self.cube(self.shift(t2, 0, 2)); Rp = self.cube(self.shift(r2, 0, -2)); Rm = self.cube(self.shift(r2, 0, 2))
        ah = by(AL, t3); bh = by(BE, t3); ch = by(GA, r3); dh = by(DE, r3)
        tr = mul(t2, r2); A = mul(r2, self.shift(mul(t2, t2), -4, 0)); B = mul(t2, self.shift(mul(r2, r2), -4, 0)); k = by(K3, tr)
        D1 = add(sub(by(K1P, A), by(K2P, B)), k); D0 = add(sub(by(K1M, A), by(K2M, B)), k)
        F = add(mul(D1, mul(mul(Tm, Rm), sub(mul(ah, Rp), mul(ch, Tp)))), mul(D0, mul(mul(Tp, Rp), sub(mul(dh, Tm), mul(bh, Rm)))))
        D = sub(D1, D0); T = mul(Tp, Tm); TR = mul(Tp, Rm); N = sub(mul(by(AL, D1), Tm), mul(by(BE, D0), Tp)); Q = sub(mul(t3, N), mul(D, T))
        S = sub(mul(by(AL, D), mul(dh, T)), mul(N, sub(add(mul(ah, Rm), mul(dh, Tp)), TR))); H = mul(sub(t2, r2), self.shift(tr, 4, 0))
        G = sub(self.times((self.kappa[0], 0), self.kappa[1], mul(mul(mul(r3, r3), mul(TR, TR)), mul(Q, Q))), mul(mul(S, S), self.cube(H)))
        rest = lambda p: sum(self.m(n1(x), w) for x, w in zip(p[0][3:], self.w[2:])) + p[1]
        F0, F1, F2 = F[0][:3]; G0, G1, G2 = G[0][:3]; f = rest(F); g = rest(G)
        return (gsub(gz(F1, G2), gz(F2, G1)), gsub(gz(F2, G0), gz(G2, F0)), gsub(gz(G1, F0), gz(F1, G0)), n1(G2) * f + n1(F2) * g, n1(G1) * f + n1(F1) * g)


def steps(constants, lift, c, z, RT, RV, number):
    """`number` Newton steps from the box |t - c| <= RT, |r - z| <= RV (units 2^-48); the first at 48 + lift places, all results at 100 or more"""
    P = 48 + lift; t = (c[0] << lift, c[1] << lift); r = (z[0] << lift, z[1] << lift); u = RT << lift; v = RV << lift; Q = max(100, P); out = []
    for _ in range(number):
        K, E, kappa, kappaE = constants[P]; DET, U, V, A, B = Forms(P, u, v, K, E, kappa, kappaE).newton(t, r); s = 1 << Q - P; q = 1 << Q
        n = DET[0] ** 2 + DET[1] ** 2; low = max(abs(DET[0]), abs(DET[1])); new = []
        for x, W, X in ((t, U, A), (r, V, B)):
            a = gz(x, DET); a = (a[0] * s + W[0] * q, a[1] * s + W[1] * q); b = gz(a, (DET[0], -DET[1])); y = ((2 * b[0] + n) // (2 * n), (2 * b[1] + n) // (2 * n))
            d = gsub(a, gz(y, DET)); new.append((y, -(-(n1(d) + (X << Q)) // low)))
        (t, u), (r, v) = new; P = Q; out.append((Q, t, r, u, v))
    return tuple(out)
