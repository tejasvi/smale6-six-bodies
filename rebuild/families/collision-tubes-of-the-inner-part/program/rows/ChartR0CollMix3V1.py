"""the rows of the chart ChartR0CollMix3V1: six equations in six unknowns X with the parameters p = (u, C, t).
The chart of two bodies that meet when t goes to 0: with the masses' unknowns a2 and a3 the lengths are e = a2 (1 + t E), d35 = a3 (1 + t F), and d_ij = D_ij / sqrt(t)."""
NX = 6
NP = 3
PARAMS = ('u', 'C', 't')
XNAMES = ('a2', 'E', 'F', 'D12', 'D13', 'D23')


def rows(X, p):
    u, C, t = p
    it = 1j * t
    a2, E, F, D12, D13, D23 = X
    c = 1 + it
    Ps = (u + a2) * (1 - it)
    Q1 = (u + a2) * (-2j)
    c2 = c * c
    P2 = Ps * Ps
    a22 = a2 * a2
    C2 = C * C * c2
    tE, tF = t * E, t * F
    e1, f1 = 1 + tE, 1 + tF
    e2, f2 = e1 * e1, f1 * f1
    ca = c * a2
    E2, F2 = E * E, F * F
    r0 = a22 * P2 * u + P2 + C * C2 * a22
    r1 = Q1 + (Ps * F - ca * E) * 3 + t * (Ps * F2 - ca * E2) * 3 + t * t * (Ps * (F2 * F) - ca * (E2 * E))
    r2 = D12 * D12 * (a22 - 1) * (E * (2 + tE)) - a22 * e2
    r3 = D13 * D13 * (P2 - C2) * (F * (2 + tF)) - P2 * f2
    r4 = D23 * D23 * (P2 - C2 * a22) * ((F - E) * (2 + tE + tF)) - a22 * P2 * (e2 * f2)
    r5 = C2 * f2 * (e2 - a22) * (D12 * D12 * D12) - (C2 * f2 - P2) * e2 * (D13 * D13 * D13) - (P2 * e2 - C2 * a22 * f2) * (D23 * D23 * D23)
    return [r0, r1, r2, r3, r4, r5]
