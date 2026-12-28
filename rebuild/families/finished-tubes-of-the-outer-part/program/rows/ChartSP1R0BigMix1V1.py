"""the rows of the chart ChartSP1R0BigMix1V1: six equations in six unknowns X with the parameters p = (u, C, t)"""
NX = 6
NP = 3
PARAMS = ('u', 'C', 't')
XNAMES = ('a2', 'w', 'd35', 'd12', 'd13', 'r')
K = 0


def rows(X, p):
    u, C, t = p
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    a2, w, h, d12, d13, r = X
    ua = u * a2
    P = [pl + mi * ua, mi + pl * ua, mi * (1 + ua)][K]
    P2 = P * P
    Cq = C * q
    Cq2 = Cq * Cq
    a22 = a2 * a2
    w2 = w * w
    e = w * d12
    e2 = e * e
    h2 = h * h
    g = Cq2 * h2
    r0 = P2 * (a22 + u) + C * Cq2 * a22
    r1 = h2 * h * (a22 + u) - a22 - u * (e2 * e)
    r2 = (a22 - 1) * (e2 - a22) - a22 * w2
    r3 = d13 * d13 * (P2 - Cq2) * (g - P2) - g * P2
    r4 = r * r * (P2 - Cq2 * a22) * (a22 * g - P2 * e2) - a22 * P2 * w2 * g
    r5 = Cq2 * g * (e2 - a22 * a22) * d12 - w2 * (Cq2 * g - P2 * P2) * (d13 * d13 * d13) - (P2 * P2 * e2 - a22 * a22 * Cq2 * g) * d12 * (r * r * r)
    return [r0, r1, r2, r3, r4, r5]
