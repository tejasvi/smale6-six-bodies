"""the equations of one chart as a straight-line program"""
NX = 6
NP = 3
PARAMS = ('l', 'a', 'x')
XNAMES = ('A', 'x1', 'y', 'y3', 'W', 'y5')
def rows(X, p):
    l = p[0]; v = l; G1 = 1.; L1 = -1. * p[1]; T1 = p[2]
    l2 = l * l; l3 = l2 * l; l6 = l3 * l3; l9 = l6 * l3; v2 = v * v; v4 = v2 * v2; v6 = v4 * v2
    C = 1. - l6 * L1; C3 = C * C * C; t = l6 * T1; pl = 1. + 1j * t; mi = 1. - 1j * t; q = pl; X0 = X[0]
    N = mi * (1. + v6 * X0); M = -2j * T1 + pl * L1 + mi * (G1 * X0); N2 = N * N; qC = q * C; qC2 = qC * qC; X02 = X0 * X0; vX = v4 * X02; SM = M * (N + qC); D2 = N2 - qC2 * vX
    R0 = N2 * (X02 + 1.) + (q * q * C3) * X02
    A = X0; As = X02; AD = X02 + 1.; A1w = 1.; Du = 1.; MS = SM; a4 = vX; e10 = l6 * v4; E = v6 * l9
    x1, y, y3, W, y5 = X[1:]; W2 = W * W; W3 = W2 * W; x12 = x1 * x1; Ac = A * As; Ey = (E * W3) * (Ac * y); E2 = Ey * Ey; A4 = a4 * a4; q4 = qC2 * qC2
    R1 = AD - Du * (x12 * x1) - (E2 * Ey) * (A1w * As)
    R2 = y3 * y3 * (a4 - 1.) * (x12 - E2 * a4) - x12
    R3 = MS * (qC2 - E2 * N2) - W2 * (qC2 * N2)
    R4 = y5 * y5 * D2 * (a4 * qC2 - N2 * x12) - N2 * x12 * qC2
    R5 = y * ((E * W3) * q4 * (x12 - E2 * A4) * (Ac * (y3 * y3 * y3)) - x12 * (q4 - E2 * (N2 * N2))) - (N2 * N2 * x12 - A4 * q4) * (y5 * y5 * y5)
    return [R0, R1, R2, R3, R4, R5]
