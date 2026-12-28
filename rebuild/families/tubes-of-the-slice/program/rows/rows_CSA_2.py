"""the equations of one chart as a straight-line program"""
NX = 6
NP = 3
PARAMS = ('l', 'a', 'x')
XNAMES = ('A', 'E1', 'F', 'G12', 'G13', 'G23')
def rows(X, p):
    l, a, x = p
    l2 = l * l; l4 = l2 * l2; l6 = l4 * l2; l9 = l6 * l2 * l; t = x * l6; it = 1j * t; C = 1 + a * l6
    A = X[0]; A2 = A * A
    mi = 1 - it; c = 1 + it; Pi = (l6 + A) * mi; Q1 = (l6 + A) * (-2j); M = mi - A * (2j * x + a * c)
    c2 = c * c; C2 = C * C * c2; P2 = Pi * Pi; ca = c * A; Cca = C * ca
    E1, F, G12, G13, G23 = X[1:]; E = l6 * E1
    tE, tF = t * E, t * F; e1, f1 = 1 + tE, 1 + tF; e2, f2 = e1 * e1, f1 * f1; E2, F2 = E * E, F * F
    r0 = P2 * (A2 + 1) + C * C2 * A2
    r1 = Q1 + (Pi * F - ca * E) * 3 + t * (Pi * F2 - ca * E2) * 3 + t * t * (Pi * (F2 * F) - ca * (E2 * E))
    r2 = G12 * G12 * (A2 - l4) * (E1 * (2 + tE)) - A2 * e2
    r3 = G13 * G13 * (P2 - l4 * C2) * (F * (2 + tF)) - P2 * f2
    r4 = G23 * G23 * (M * (Pi + Cca)) * ((F - E) * (2 + tE + tF)) - A2 * P2 * (e2 * f2)
    r5 = C2 * f2 * (l4 * e2 - A2) * (G12 * G12 * G12) - l9 * (l4 * C2 * f2 - P2) * e2 * (G13 * G13 * G13) - (M + x * (Pi * E - Cca * F)) * (Pi * e1 + Cca * f1) * (G23 * G23 * G23)
    return [r0, r1, r2, r3, r4, r5]
