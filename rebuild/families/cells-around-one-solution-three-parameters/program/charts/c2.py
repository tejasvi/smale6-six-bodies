# chart c2 (one far body, scale of the far body): ten equations in ten unknowns x and three parameters p


def de(E, y, zz):
    a = 1.0 + E * y
    aa = a * a
    return y * (aa + a + 1.0) + aa * a * zz


def rows(x, p):
    P, S, Q, T, w, z, D, y0, y1, V = x
    N, a, l = p[0], p[1], p[2]
    N2 = N * N
    E = N2 * N
    A = a * E
    KT = l * E * T
    A2 = 2.0 - A
    n0 = P - E * S
    P1 = P - A * (A2 * P)
    Z = a * (A2 * P) - S
    E2 = E * E
    ww = w * w
    zz = z * z
    ED = E * D
    dd = D * (2.0 * z + ED)
    V2 = V * V
    q0 = y0 * (2.0 + E * y0)
    q1 = y1 * (2.0 + E * y1)
    EPw = E * (P * ww)
    R0 = 1.0 + E * q0
    NKT = N * KT
    AKT = E * KT
    return [S + Q + AKT,
            ww * w * (E2 * E2 - n0 * P1) - 1.0,
            zz * z * (E - n0 * Q) - 1.0,
            de(E, y0, 0.0 - n0 * T),
            zz * z * (2.0 - Z * Q) + D * ((3.0 * (z * (z + ED)) + ED * ED) * (E + P1 * Q)),
            de(E, y1, P1 * T),
            V2 * V * (1.0 + E2 * E2 * (Q * T)) - 1.0,
            (P + n0) * ww - Q * dd + NKT * (q0 - q1),
            EPw + (Q - S) * zz - P * dd + NKT * (R0 - V2),
            N2 * (EPw + Q * zz) + n0 * q0 - S - P * q1 - Q * V2 + AKT * R0]
