# chart cb1 (two far bodies, corner, first form): ten equations in ten unknowns x and three parameters p


def rows(x, p):
    P, S, Q2, Q3, w, z2, z3, D2, D3, V = x
    u, r, c = p[0], p[1], p[2]
    N2 = u * u
    N3 = N2 * u
    N5 = N3 * N2
    N9 = N3 * N3 * N3
    A = N3
    H = N3 * r
    HB = r
    ES = N5 * (r * S)
    B9 = N9 * (r * r * r)
    B1 = N3 * (N3 * B9)
    B0 = N3
    B6 = B9
    EF = N5 * r
    cQ2 = c * Q2
    SW = S
    A2 = 2.0 - A
    n0 = P - ES
    gP = A * (A2 * P)
    P1 = P - gP
    Z = A2 * P - N2 * (r * S)
    ww = w * w
    y2 = z2 * z2
    y3 = z3 * z3
    V2 = V * V
    h2 = H * D2
    h3 = H * D3
    d2 = D2 * (2.0 * z2 + h2)
    d3 = D3 * (2.0 * z3 + h3)
    mix = cQ2 * y2 + Q3 * y3
    PW = EF * (P * ww)
    return [SW + cQ2 + Q3,
            ww * w * (B1 - n0 * P1) - 1.0,
            y2 * z2 * (B0 - n0 * Q2) - 1.0,
            y3 * z3 * (B0 - n0 * Q3) - 1.0,
            y2 * z2 * (2.0 - Z * Q2) + HB * (D2 * ((3.0 * (z2 * (z2 + h2)) + h2 * h2) * (B0 + P1 * Q2))),
            y3 * z3 * (2.0 - Z * Q3) + HB * (D3 * ((3.0 * (z3 * (z3 + h3)) + h3 * h3) * (B0 + P1 * Q3))),
            V2 * V * (1.0 + B6 * (Q2 * Q3)) - 1.0,
            (P + n0) * ww - cQ2 * d2 - Q3 * d3,
            PW + N2 * mix - N2 * (S * y2) - Q3 * V2 - P * d2,
            PW + N2 * mix - N2 * (S * y3) - cQ2 * V2 - P * d3]
