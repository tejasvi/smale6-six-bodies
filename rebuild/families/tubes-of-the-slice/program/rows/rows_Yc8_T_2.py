"""the equations of one chart as a straight-line program"""
NX = 6
NP = 3
PARAMS = ('l', 'a', 'x')
XNAMES = ('A', 'X1', 'x2', 'y3', 'W', 'x5')
def rows(X, p):
    l = p[0]; v = l; G1 = 1.; L1 = -1. * p[1]; T1 = p[2]
    l2 = l * l; l3 = l2 * l; l6 = l3 * l3; l9 = l6 * l3; v2 = v * v; v4 = v2 * v2; v6 = v4 * v2
    C = 1. - l6 * L1; C3 = C * C * C; t = l6 * T1; pl = 1. + 1j * t; mi = 1. - 1j * t; q = pl; X0 = X[0]
    N = mi * (1. + v6 * X0); M = -2j * T1 + pl * L1 + mi * (G1 * X0); N2 = N * N; qC = q * C; qC2 = qC * qC; X02 = X0 * X0; vX = v4 * X02; SM = M * (N + qC); D2 = N2 - qC2 * vX
    R0 = N2 * (X02 + 1.) + (q * q * C3) * X02
    A = X0; As = X02; AD = X02 + 1.; A1w = 1.; Du = 1.; MS = SM; a4 = vX; e10 = l6 * v4; E = v6 * l9
    X1, x2, y3, W, x5 = X[1:]; W2 = W * W; W3 = W2 * W; X12 = X1 * X1; G = qC2 * (x2 * x2); F = qC2 * G; Ac = A * As; Ez = (E * W3) * Ac; E2 = Ez * Ez; A4 = a4 * a4
    R1 = (E2 * Ez) * (x2 * x2 * x2) * AD - A1w * As - Du * (X12 * X1)
    R2 = y3 * y3 * (a4 - 1.) * (X12 - a4) - X12
    R3 = MS * (E2 * G - N2) - W2 * (G * N2)
    R4 = x5 * x5 * D2 * (E2 * (a4 * G) - N2 * X12) - N2 * X12 * G
    R5 = F * (X12 - A4) * (y3 * y3 * y3) - X12 * (E2 * F - N2 * N2) - Ez * (N2 * N2 * X12 - E2 * (A4 * F)) * (x5 * x5 * x5)
    return [R0, R1, R2, R3, R4, R5]
