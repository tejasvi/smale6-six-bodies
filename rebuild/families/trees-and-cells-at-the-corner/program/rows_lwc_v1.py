"""rows_lwc_v1.py): the rows of the corner charts LW1K LW1A LW1Sp LW1Sm (rows_LW1*_v1.py of) as ONE program for all four charts, ten unknowns
x = (Q, D, N, W0, R23, r2, r1, u, t, P); the operations stand in the order of the Lean definitions FS3LW.Core.* (module FS3LW.CoreV1), so that the kernel sees equal terms.
s is stored as s + 2.  Inputs of core: E, G2 = g^2, H = a^4, k, s as registers."""
NX = 10
NP = 3


def core(x, E, G2, H, k, s, one):
    Q, D, N, W0, R23, r2, r1, u, t, X9 = x
    E2 = E * E
    E4 = E2 * E2
    E8 = E4 * E4
    k2 = k * k
    G = G2 * G2
    G3 = G * G2
    G5 = G * G3
    G12 = G3 * (G3 * (G3 * G3))
    G15 = G5 * (G5 * G5)
    b0 = 1 + G
    z = 1 + E8 * s
    B = b0 * z
    B2 = B * B
    kD = k2 * D
    h = (E8 * k2) * G3
    e1 = (E8 * k2) * G5
    k6 = k2 * (k2 * k2)
    E28 = (E8 * E8) * (E8 * E4)
    E36 = E28 * E8
    d1 = (E36 * k6) * G15
    M = Q - E8 * kD
    P = (b0 * Q - (E8 * G) * kD) - (E8 * e1) * N
    X = P * Q - d1
    bb = b0 * b0
    r12 = bb * (r2 + E8 * u)
    W1 = b0 * W0 + E8 * t
    K1 = Q * (e1 * N - kD) + (((E28 * k6) * (G12 * B2)) * b0 + (E28 * k6) * G15)
    d01 = r1 - r2
    PM = P * M - d1
    f01 = (r1 * r1 * r1) * (PM * PM) - 1
    r23 = r2 * r2 * r2
    f02 = r23 * (X * X) - 1
    X12 = X + E8 * K1
    f12 = ((u * (3 * (r2 * r2) + E8 * (u * (3 * r2 + E8 * u)))) * (X12 * X12) + r23 * (K1 * (2 * X + E8 * K1))) - s * (4 + E8 * (s * (6 + E8 * (s * (4 + E8 * s)))))
    y23 = B2 - G3 * (Q * N)
    R3 = R23 * R23 * R23
    f23 = R3 * (y23 * y23) - B2 * B2
    y13 = B2 - G3 * (M * N)
    f13 = (W1 * (3 * (R23 * R23) + h * (W1 * (3 * R23 + h * W1)))) * (y13 * y13) + R3 * ((N * D) * (2 * B2 - G3 * (N * (M + Q))))
    R03 = R23 + e1 * W0
    y03 = 1 + P * N
    f03 = (R03 * R03 * R03) * (y03 * y03) - 1
    s32 = ((W0 * (kD - e1 * N) - M * t) - 2 * (N * R23)) - e1 * (P * r2 - M * r12)
    Qu = bb * (Q * u)
    T10 = ((((2 * G) * (kD * r2) + e1 * (N * r2)) - H * (M * d01)) + Qu) - kD * r12
    mG = 1 - G
    s12 = (((N * t - mG * Qu) - G * (kD * r12)) + H * (P * d01)) - b0 * T10
    s02 = (N * W0 - (b0 * mG) * (Q * r2)) + E8 * T10
    f9 = X9 - P
    return [f02, f01, f12, f23, f13, f03, s32, s12, s02, f9]


def cons(p, v):
    """the constant v as a register of the recorder (a number outside of it)"""
    r = p[0]
    return type(r)(r.P, r.P.cst(v, 0)) if hasattr(r, "P") and hasattr(r, "i") else float(v)


def pre(kind, p, one):
    """registers (E, G2, H, k, s) of the chart"""
    E = p[0]
    if kind == 'K':
        g = (E * E) * p[1]
        a2 = p[1] * p[1]
        return E, g * g, a2 * a2, one, p[2] - 2
    if kind == 'A':
        g = E * E
        return E, g * g, one, p[2], p[1] - 2
    g = (E * E) * p[1]
    a2 = p[1] * p[1]
    return E, g * g, a2 * a2, p[2], (one if kind == "Sp" else cons(p, -1))
