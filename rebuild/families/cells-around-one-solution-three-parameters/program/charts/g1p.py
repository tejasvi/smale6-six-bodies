# chart g1p (large light body, root form): ten equations in ten unknowns x and three parameters p


def de(a, y, zz):
    aa = a * a
    return y * (aa + a + 1.0) + aa * a * zz


def rows(x, p):
    P, S, Q, T, w, z, D, y0, y1, V = x
    mu, h, r = p[0], p[1], p[2]
    r2 = r * r
    r4 = r2 * r2
    k = h * r2
    kS = k * S
    n = P - kS
    Z = (P - mu * P) - kS
    ww = w * w
    zz = z * z
    kD = k * D
    dd = D * (2.0 * z + kD)
    V2 = V * V
    q0 = y0 * (2.0 + k * y0)
    q1 = y1 * (2.0 + (mu * k) * y1)
    kPw = k * (P * ww)
    R0 = 1.0 + k * q0
    rQ = r4 * Q
    h2 = h * h
    return [S + rQ + T,
            ww * w * ((k * k) * k - n * P) - 1.0,
            zz * z * (1.0 - n * Q) - 1.0,
            de(1.0 + k * y0, y0, 0.0 - n * T),
            zz * z * (2.0 - Z * Q) + kD * ((3.0 * (z * (z + kD)) + kD * kD) * (1.0 + mu * (P * Q))),
            de(1.0 + (mu * k) * y1, y1, P * T),
            V2 * V * (1.0 + (mu * ((k * k) * (k * k))) * (Q * T)) - 1.0,
            (P + n) * ww - rQ * dd + T * (q0 - mu * q1),
            kPw + (rQ - S) * zz - P * dd + T * (R0 - V2),
            (kPw + rQ * zz) + n * q0 - S - mu * (P * q1) - rQ * V2 + T * R0]
