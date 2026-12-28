"""the six equations of the chart ChartSXMix1FE2pm2pm2p2p0p0E0p5p6p0p1p5V1 in its own unknowns; K, EX, MU, MC, MT, E2 = its class and exponents"""
NX = 6
NP = 3
PARAMS = ('s', 'C_or_a', 'x')
XNAMES = ('a2', 'e', 'd35', 'd12', 'd13', 'd23')
K, EX, MU, MC, MT, E2 = 0, (2, -2, -2, 2, 0, 0), 4, 0, 0, (0, 5, 6, 0, 1, 5)

def rows(X, p, orders=None):
    s, c3, x3 = p
    pw = {1: s}

    def sp(n):
        if n not in pw:
            h = n // 2
            pw[n] = sp(h) * sp(n - h)
        return pw[n]

    class G:
        def __init__(self, v, o=0, b=0):
            self.v, self.o, self.b = v, o, b

        def add(self, b, sg):
            o, k = min(self.o, b.o), min(self.b, b.b)
            v = self.v if self.o == o else self.v * sp(self.o - o)
            w = b.v if b.o == o else b.v * sp(b.o - o)
            v = v if self.b == k else v * 2 ** (self.b - k)
            w = w if b.b == k else w * 2 ** (b.b - k)
            return G(v + w if sg > 0 else v - w, o, k)

        def __add__(self, b):
            return self.add(b, 1)

        def __sub__(self, b):
            return self.add(b, -1)

        def __mul__(self, b):
            return G(self.v * b.v, self.o + b.o, self.b + b.b)
    one = G(1)
    u = G(1, MU)
    it = G(1j * x3, MT)
    C = G(c3) if MC == 0 else one + G(c3, MC)
    pl, mi = one + it, one - it
    q = pl if K == 2 else mi
    a2, e, h, d12, d13, d23 = [G(X[j], EX[j], E2[j]) for j in range(6)]
    ua = u * a2
    P = [pl + mi * ua, mi + pl * ua, mi * (one + ua)][K]
    P2 = P * P
    Cq = C * q
    Cq2 = Cq * Cq
    a22, e2, h2 = a2 * a2, e * e, h * h
    g = Cq2 * h2
    f = P2 * e2
    s12, s13, s23 = d12 * d12, d13 * d13, d23 * d23
    out = [P2 * (a22 + u) + C * Cq2 * a22,
           h2 * h * (a22 + u) - a22 - u * (e2 * e),
           s12 * (a22 - one) * (e2 - a22) - a22 * e2,
           s13 * (P2 - Cq2) * (g - P2) - g * P2,
           s23 * (P2 - Cq2 * a22) * (a22 * g - f) - a22 * f * g,
           Cq2 * g * (e2 - a22 * a22) * (s12 * d12) - e2 * (Cq2 * g - P2 * P2) * (s13 * d13) - (P2 * f - a22 * a22 * Cq2 * g) * (s23 * d23)]
    if orders is not None:
        orders[:] = [r.o for r in out]
    return [r.v for r in out]
