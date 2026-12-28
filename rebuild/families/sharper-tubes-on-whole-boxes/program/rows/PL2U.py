"""the rows of the chart ChPL2UV1: six unknowns (plain chart), polynomials in the unknowns X with the parameters p"""
NX = 6
NP = 3
PARAMS = ('lam', 'p1', 'p2')
XNAMES = ('a2', 'e', 'd35', 'd12', 'd13', 'd23')


def rows(X, p):
    lam, p1, p2 = p
    a2, e, h, d12, d13, d23 = X
    L = lam * lam
    u, t, v = L, L * p1, L * p2
    r2, r3 = 1 + u, 1 + v
    it = 1j * t
    c, P = 1 - it, 1 - it + r2 * a2 * (1 + it)
    P2 = P * P
    Cq = r3 * c
    Cq2 = Cq * Cq
    a22 = a2 * a2
    e2 = e * e
    h2 = h * h
    g = Cq2 * h2
    f = P2 * e2
    s12, s13, s23 = d12 * d12, d13 * d13, d23 * d23
    r0 = P2 * (a22 + r2) + r3 * Cq2 * a22
    r1 = h2 * h * (a22 + r2) - a22 - r2 * (e2 * e)
    r_2 = s12 * (a22 - 1) * (e2 - a22) - a22 * e2
    r_3 = s13 * (P2 - Cq2) * (g - P2) - g * P2
    r_4 = s23 * (P2 - Cq2 * a22) * (a22 * g - f) - a22 * f * g
    r_5 = Cq2 * g * (e2 - a22 * a22) * (s12 * d12) - e2 * (Cq2 * g - P2 * P2) * (s13 * d13) - (P2 * f - a22 * a22 * Cq2 * g) * (s23 * d23)
    return [r0, r1, r_2, r_3, r_4, r_5]
