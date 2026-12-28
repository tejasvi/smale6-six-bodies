"""Chart 5e: the corner of chart e with S inside, for the roots that stay finite at S.
Parameters (S, v, d) as in chart 5r. With s = 4 S the unknowns are A = s^6 / a^2, j = a l, u = s^3 (U + e E0l / a), n = n s, R = R / s, k = k / s^2, P, D = D s^3 / (e v), Y = s^3 Y2, theta, eta. S enters only through S^3.
Exact: + - *, Gaussian integers and binary fractions."""
NX = 11
NP = 3
PARAMS = ('S', 'v', 'd')


def rows(z, p):
    S, v, d = p
    d2 = d * d
    e = d2 * d                     # 1 - x
    x = 1 - e
    W = 2 - e                      # 1 + x
    w = x * x
    x3 = w * x
    w1 = 1 + w
    w12 = w1 * w1
    w13 = w12 * w1
    s3 = 64 * (S * S * S)          # (4 S)^3
    v2 = v * v
    K = 0.015625 * (v2 * v)        # K / s^3
    c = K * e
    t0 = c * e                     # tau^3 / s^3
    t3 = t0                        # stands with q0 s^3, k5 s^3 ..
    A, j, u, n, R, k, P, D, Y, th, eta = z
    we = w12 * eta
    h = (x3 - 1j) * eta            # 1 / (x^3 - i)
    jA = j * A
    M = 0.015625 * (W * w * we) * jA
    q0 = (e * v) * M              # E0l / a
    ut = u
    gam = 1 - c * ut + t3 * q0     # g / a
    b = 1 + (w * c) * ut + t3 * q0           # b / a
    K0 = 0.015625 * A * (W * we)
    k5 = K0 * x3
    kap = K0 * (w13 * th)
    p5 = t3 * k5
    Y2 = Y
    Y1 = Y2 - (e * e * v) * D
    wy = w * Y1
    vy = w1 * Y2
    cy1 = c * wy
    cy2 = c * vy
    e1 = 1 - cy1
    e2 = 1 - cy2
    pp = 1 + w * e2
    TQ = (0.0625 * v2) * d2 * (w * P)         # tau^2 w Q
    kk = k * k
    nn = n * n
    n3 = nn * n
    R2 = R * R
    R3 = R2 * R
    X = jA * kk
    ga2 = gam * gam
    ga3 = ga2 * gam
    b2 = b * b
    b3 = b2 * b
    De = (c * w1) * ut             # b - gam
    gp = gam - p5
    gp2 = gp * gp
    c3 = 3 - cy2 * (3 - cy2)
    wV = W * (x3 + w13 * (th * j))
    F1 = P * P * P * (wV * wV) + we
    F3 = W * (1 - j * gam) - c * (w1 * x3 * h) * n3
    F4 = x3 * h * (n3 * R3 - 1) + 1 - R3 * (W * j * u)
    F5 = kk * k * A - b + p5
    F9 = u * ((3 * ga2 + De * (3 * gam + De)) * gp2 - ga3 * (2 * gp + De)) - b3 * gp2 * (Y * c3)
    Uu = ut - e * q0               # U
    A8 = s3 * (c * Uu - 1) + 3 * (W * Y2 + (w * e * v) * D) + K * (wy * wy * (3 - cy1) - b * (Y2 * vy) * (3 - cy2) + 3 * (w * ut + e * q0) * Y2) - q0
    bg = b * gam
    F8 = w1 * (A8 * (bg * bg) + e1 * e1 * e1 * (kap * (2 * bg + t3 * kap)) + (1 + s3 * t0) * (k5 * (2 * b - p5)) * ga3) + k5 * (b3 * (e2 * e2 * e2) * (2 * gam - p5) - (2 * b - p5) * ga3)
    F10 = W * (1 - X * (R2 - TQ)) + K * (w * ut + e * q0 + w * (w1 * Y1 - b * Y2))
    F11 = W * (X * gam * (1 + nn * (w * TQ)) - nn * b) + nn * (K * w) * (b * (w1 * Y1 - Uu * (1 - (w * c) * Y2) - (1 + 2 * w) * Y2))
    F12 = b * (w * w1 * D - M * pp) - (w1 * M) * (e * (W * X)) * TQ
    RT = th * th - 1 - s3 * t0
    RE = eta * ((x3 - 1j) * (x3 - 1j)) - 1
    return [F1, F3, F4, F5, F8, F9, F10, F11, F12, RT, RE]
