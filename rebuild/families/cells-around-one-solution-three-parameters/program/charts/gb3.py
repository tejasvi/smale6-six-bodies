# chart gb3 (large light body, scale of the last body): ten equations in ten unknowns x and three parameters p


def rows(x, p):
    P, S, Q2, Q3, w, z2, z3, D2, D3, V = x
    mu, h, c = p[0], p[1], p[2]
    h3 = (h * h) * h
    hS = h * S
    cQ2 = c * Q2
    n = P - hS
    Z = (P - mu * P) - hS
    ww = w * w
    y2 = z2 * z2
    y3 = z3 * z3
    V2 = V * V
    k2 = h * D2
    k3 = h * D3
    d2 = D2 * (2.0 * z2 + k2)
    d3 = D3 * (2.0 * z3 + k3)
    mix = h * (P * ww) + (cQ2 * y2 + Q3 * y3)
    mP = mu * P
    return [S + cQ2 + Q3,
            ww * w * (h3 - n * P) - 1.0,
            y2 * z2 * (1.0 - n * Q2) - 1.0,
            y3 * z3 * (1.0 - n * Q3) - 1.0,
            y2 * z2 * (2.0 - Z * Q2) + k2 * ((3.0 * (z2 * (z2 + k2)) + k2 * k2) * (1.0 + mP * Q2)),
            y3 * z3 * (2.0 - Z * Q3) + k3 * ((3.0 * (z3 * (z3 + k3)) + k3 * k3) * (1.0 + mP * Q3)),
            V2 * V * (1.0 + (mu * h3) * (Q2 * Q3)) - 1.0,
            (P + n) * ww - cQ2 * d2 - Q3 * d3,
            mix - S * y2 - Q3 * V2 - P * d2,
            mix - S * y3 - cQ2 * V2 - P * d3]
