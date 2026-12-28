"""the equations of one chart as a straight-line program"""
NX = 6
NP = 3
PARAMS = ('s', 'b', 't')
XNAMES = ('X0', 'Z1', 'X2', 'Z3', 'Z4', 'Z5')
def rows(X, p):
    s, b, t = p
    X0, Z1, X2, Z3, Z4, Z5 = X
    s2 = s * s; s4 = s2 * s2; s6 = s4 * s2; s12 = s6 * s6; g = s12 * s6; g2 = g * g; s24 = s12 * s12; s48 = s24 * s24; s84 = s48 * g2; s108 = s84 * s24; s90 = s84 * s6
    pl = 1. + 1j * t; mi = 1. - 1j * t
    P = mi * (1. + X0); q = pl
    C = 1. - b * g; X02 = X0 * X0; X04 = X02 * X02; L2 = X02 + g2; P2 = P * P; q2 = q * q; C2 = C * C; Cq2 = C2 * q2
    B = b * X02 + g * (1. + X2 * L2); B2 = B * B; Z12 = Z1 * Z1; d = g2 * X2; h = 1. + d; h2 = h * h; G = Cq2 * h2
    R0 = P2 * L2 + (C2 * C * q2) * X02
    R1 = 1. + X2 * (3. + d * (3. + d)) * L2 - s90 * (B2 * B) * (Z12 * Z1)
    R2 = Z3 * Z3 * (X02 - s24) * (s84 * (B2 * Z12) - X02) - X02 * Z12
    R3 = Z4 * Z4 * (P2 - Cq2) * (G - P2) - G * P2
    R4 = Z5 * Z5 * (s24 * P2 - Cq2 * X02) * (X02 * G - s84 * (P2 * (B2 * Z12))) - X02 * P2 * Z12 * G
    R5 = L2 * (Cq2 * G * (s108 * (B2 * Z12) - X04) * (Z3 * Z3 * Z3) - (s108 * (P2 * P2 * (B2 * Z12)) - X04 * (Cq2 * G)) * (Z5 * Z5 * Z5)) - Cq2 * Z12 * (Z4 * Z4 * Z4) * (Cq2 * h - P2)
    return [R0, R1, R2, R3, R4, R5]
