"""the rows of the chart ChCO3UV1: seven unknowns (collapse chart), polynomials in the unknowns X with the parameters p"""
NX = 7
NP = 3
PARAMS = ('lam', 'p1', 'p2')
XNAMES = ('a2', 'beta', 'x0', 'x1', 'x2', 'x3', 'x4')


def rows(X, p):
    lam, p1, p2 = p
    a2, be, x0, x1, x2, x3, x4 = X
    L = lam * lam
    u, t, v = L, L * p1, L * p2
    r2, r3 = 1 + u, 1 + v
    it = 1j * t
    c, P = 1 + it, (1 + r2 * a2) * (1 - it)
    a22 = a2 * a2
    A1 = a22 + a2 + 1 - lam * be
    A2 = be * be + ((((L*(L*(-L*p1**2 + p1*(-2*p1 - 2*1j)) + p1*(-p1 - 4*1j) + 1) - 2*1j*p1 + 2) * a2 + (L*(-2*L*p1**2 + p1*(-2*p1 - 4*1j)) - 4*1j*p1 + 2)) * a2 + (L*(L*(L*(L*p1**2*(-p2**3 - 1) + p1*(p1*(-3*p2**2 - 3) + 2*1j*p2**3 - 2*1j)) + p1*(p1*(-3*p2 - 3) + 6*1j*p2**2 - 6*1j) + p2**3 + 1) + p1*(-3*p1 + 6*1j*p2 - 6*1j) + 3*p2**2 + 3) - 2*1j*p1 + 3*p2 + 3)) * a2 + (L*(L*(-2*L*p1**2 + p1*(-4*p1 - 4*1j)) + p1*(-2*p1 - 8*1j) + 2) - 4*1j*p1 + 4)) * a2 + (L*(-L*p1**2 + p1*(-p1 - 2*1j)) - 2*1j*p1 + 1)
    P2 = P * P
    P4 = P2 * P2
    g = r3 * c
    g2 = g * g
    g4 = g2 * g2
    a4 = a22 * a22
    E, F = x0, x1
    e1, f1 = 1 + t * E, 1 + t * F
    e2, f2 = e1 * e1, f1 * f1
    d2, d3, d4 = x2 * x2, x3 * x3, x4 * x4
    w = c * r2 * a2
    E2, F2_ = E * E, F * F
    Q1 = -2j * (1 + r2 * a2)
    F1 = Q1 + 3 * (P * F - w * E) + 3 * t * (P * F2_ - w * E2) + t * t * (P * F2_ * F - w * E2 * E)
    F2 = d2 * (a22 - 1) * E * (2 + t * E) - a22 * e2
    F3 = d3 * (P2 - g2) * F * (2 + t * F) - P2 * f2
    F4 = d4 * (P2 - a22 * g2) * (F - E) * (2 + t * (F + E)) - a22 * P2 * e2 * f2
    F5 = g2 * f2 * (d2 * x2) * (e2 - a22) - (d3 * x3) * (g2 * f2 - P2) * e2 - (d4 * x4) * (P2 * e2 - a22 * g2 * f2)
    return [A1, A2, F1, F2, F3, F4, F5]
