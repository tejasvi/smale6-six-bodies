# chart c1q (one far body, very heavy free body): ten equations in ten unknowns x and three parameters p


def de(E, q, y, zz):
    a = 1.0 + E * (q * y)
    aa = a * a
    return y * (aa + a + 1.0) + aa * a * zz


def rows(x, p):
    P, S, Q, T, w, z, D, y0, y1, V = x
    N, e, q = p[0], p[1], p[2]
    N2 = N * N
    A = N2 * N
    E = e * A
    KT = A * T
    Eq = E * q
    A2 = 2.0 - A
    n0 = P - E * S
    P1 = P - A * (A2 * P)
    Z = A2 * P - e * S
    E2 = E * E
    ww = w * w
    zz = z * z
    ED = E * D
    dd = D * (2.0 * z + ED)
    V2 = V * V
    q0 = q * (y0 * (2.0 + Eq * y0))
    q1 = q * (y1 * (2.0 + Eq * y1))
    EPw = E * (P * ww)
    R0 = 1.0 + E * q0
    NKT = N * KT
    AKT = A * KT
    return [S + Q + AKT,
            ww * w * (E2 * E * A - n0 * P1) - 1.0,
            zz * z * (A - n0 * Q) - 1.0,
            de(E, q, y0, 0.0 - n0 * T),
            zz * z * (2.0 - Z * Q) + e * (D * ((3.0 * (z * (z + ED)) + ED * ED) * (A + P1 * Q))),
            de(E, q, y1, P1 * T),
            V2 * V * (1.0 + E2 * E2 * (Q * (q * T))) - 1.0,
            (P + n0) * ww - Q * dd + NKT * (q0 - q1),
            EPw + (Q - S) * zz - P * dd + NKT * (R0 - V2),
            N2 * (EPw + Q * zz) + n0 * q0 - S - P * q1 - Q * V2 + AKT * R0]
