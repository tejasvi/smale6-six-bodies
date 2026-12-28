"""the rows of the chart ChartSP1R0PlMix1V1: six equations in six unknowns X with the parameters p = (u, C, t)"""
NX = 6
NP = 3
PARAMS = ('u', 'C', 't')
XNAMES = ('a2', 'e', 'd35', 'd12', 'd13', 'd23')
K = 0


def rows(X, p):
    u, C, t = p
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    a2, e, h, d12, d13, d23 = X
    ua = u * a2
    P = [pl + mi * ua, mi + pl * ua, mi * (1 + ua)][K]
    P2 = P * P
    Cq = C * q
    Cq2 = Cq * Cq
    a22 = a2 * a2
    e2 = e * e
    h2 = h * h
    g = Cq2 * h2
    f = P2 * e2
    s12, s13, s23 = d12 * d12, d13 * d13, d23 * d23
    r0 = P2 * (a22 + u) + C * Cq2 * a22
    r1 = h2 * h * (a22 + u) - a22 - u * (e2 * e)
    r2 = s12 * (a22 - 1) * (e2 - a22) - a22 * e2
    r3 = s13 * (P2 - Cq2) * (g - P2) - g * P2
    r4 = s23 * (P2 - Cq2 * a22) * (a22 * g - f) - a22 * f * g
    r5 = Cq2 * g * (e2 - a22 * a22) * (s12 * d12) - e2 * (Cq2 * g - P2 * P2) * (s13 * d13) - (P2 * f - a22 * a22 * Cq2 * g) * (s23 * d23)
    return [r0, r1, r2, r3, r4, r5]
