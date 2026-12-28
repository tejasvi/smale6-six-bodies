# chart g1q (large light body, quotient form): ten equations in ten unknowns x and three parameters p


def de(a, y, zz):
    aa = a * a
    return y * (aa + a + 1.0) + aa * a * zz


def rows(x, p):
    P, S, Q, T, w, z, D, y0, y1, V = x
    mu, h, q = p[0], p[1], p[2]
    h2 = h * h
    mh = mu * h
    hq = h * q
    n = P - h * S
    Z = (P - mu * P) - h * S
    ww = w * w
    zz = z * z
    hD = h * D
    dd = D * (2.0 * z + hD)
    V2 = V * V
    q0 = q * (y0 * (2.0 + hq * y0))
    q1 = q * (y1 * (2.0 + (mu * hq) * y1))
    hPw = h * (P * ww)
    R0 = 1.0 + h * q0
    return [S + Q + T,
            ww * w * (h2 * h - n * P) - 1.0,
            zz * z * (1.0 - n * Q) - 1.0,
            de(1.0 + hq * y0, y0, 0.0 - n * T),
            zz * z * (2.0 - Z * Q) + hD * ((3.0 * (z * (z + hD)) + hD * hD) * (1.0 + mu * (P * Q))),
            de(1.0 + (mu * hq) * y1, y1, P * T),
            V2 * V * (1.0 + ((mh * (h2 * h)) * q) * (Q * T)) - 1.0,
            (P + n) * ww - Q * dd + T * (q0 - mu * q1),
            hPw + (Q - S) * zz - P * dd + T * (R0 - V2),
            (hPw + Q * zz) + n * q0 - S - mu * (P * q1) - Q * V2 + T * R0]
