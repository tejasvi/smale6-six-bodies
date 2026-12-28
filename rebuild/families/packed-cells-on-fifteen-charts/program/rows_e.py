"""Chart e: the surfaces S(c;a,b) and T(c;a,b) where they meet: nearly equal outer masses, x = sqrt(m_a / m_b) -> 1, and a light third body.
Parameters (L, V, d): d = (1 - x)^(1/3), tau = L d^2, V = (1 - x) / q (q = m_T x). K = L^3 = tau^3 / (1 - x)^2; S is L = 0, T is K = -3/2 at d = 0. d = 0 (masses to infinity) is an ordinary point.
Unknowns, in those of chart q (e = d^3 = 1 - x): a, l, u = U / e, n, R, k, Q = P / d^2, y1 = Y2 / e - D, y2 = Y2 / e, theta, eta.
The rows in the rows F of chart q: F1, F3 / e, F4, F5, (1 + w) F8 - F9, e F9, F10 / e, F11 / e, F12, R1, R2. Exact: + - * and Gaussian integers."""
NX = 11
NP = 3
PARAMS = ('L', 'V', 'd')


def rows(z, p):
    L, V, d = p
    d2 = d * d
    e = d2 * d                     # 1 - x
    x = 1 - e
    W = 2 - e                      # 1 + x
    w = x * x
    x3 = w * x
    w1 = 1 + w
    w12 = w1 * w1
    w13 = w12 * w1
    L2 = L * L
    K = L2 * L                     # tau^3 / (1 - x)^2
    c = K * e                      # tau^3 / (1 - x)
    t3 = c * e
    T = 1 + t3
    V2 = V * V
    V3 = V2 * V
    a, l, U, n, R, k, P, D, Y2, th, eta = z
    Y1 = Y2 - e * D
    h = (x3 - 1j) * eta            # 1 / (x^3 - i)
    E0l = (K * V2 * e) * (W * w * w12) * (eta * l)
    K5 = (K * V3) * (W * x3 * w12) * eta
    kap = (K * V3) * (W * w13 * w12) * (eta * th)
    wy = w * Y1
    vy = w1 * Y2
    cy1 = c * wy
    cy2 = c * vy
    e1 = 1 - cy1
    e2 = 1 - cy2
    g = a * (1 - c * U)
    B1 = K * (a * (w * U)) + c * (w1 * E0l)      # tau^3 b1 / (1 - x)
    b = a + e * B1
    kk = k * k
    nn = n * n
    n3 = nn * n
    ab = a * b
    g2 = g * g
    b2 = b * b
    a2 = a * a
    abg = a2 * b2 * g2
    g3 = g2 * g
    R3 = R * R * R
    TQ = (L2 * d2) * (w * P)       # tau^2 w Q
    lk = l * kk
    lkg = lk * g
    X4 = kap * (2 * (g * b) + t3 * kap)
    X5 = K5 * (2 * ab - t3 * K5)
    X2 = K5 * (2 * (a * g) - t3 * K5)
    wV = W * (x3 + w13 * (th * (a * l)))
    F1 = P * P * P * (wV * wV) + w12 * eta
    F3 = W * (1 - l * g) - c * (w1 * x3 * h) * n3
    F4 = x3 * h * (n3 * R3 - 1) + 1 - R3 * (W * (l * (a * U + e * E0l)))
    F5 = kk * k - ab + t3 * K5
    B9 = b2 * b * (e2 * e2 * e2) * X2 - X5 * g3
    F9 = w1 * abg * (a * (U - 3 * Y2) + e * E0l + b * (Y2 * cy2 * (3 - cy2)) - 3 * (e * B1) * Y2) - e * B9
    A8 = a * (c * U - 1 + 3 * (W * Y2 + w * D)) + K * (a * (wy * wy) * (3 - cy1) - b * (Y2 * vy) * (3 - cy2)) - E0l + 3 * (B1 * Y2)
    F8 = w1 * (abg * A8 + a2 * a * (e1 * e1 * e1) * X4 + X5 * g3 * T) + B9
    F10 = W * (a - lk * (R * R - TQ)) + B1 + K * (w1 * (wy * a) - w * (Y2 * b))
    E11 = w1 * Y1 - U + w * (c * (U * Y2)) - (1 + 2 * w) * Y2
    F11 = W * (lkg * (1 + nn * (w * TQ)) - nn * ab) + nn * K * (w * ab) * E11
    be = b * (1 - w * (c * Y2))
    TL = e * (W * (TQ * lkg))
    A1 = TL - t3 * (w1 * (ab * D))
    PP = nn * (3 * TL - A1 + ab * (1 + c * E11))
    F12 = 2 * D * (ab * kk) * g2 + (K * V2) * w12 * eta * ((w * (be * g + A1) - ab) * PP - e * W * (be * (lkg * g)))
    R1 = th * th - T
    R2 = eta * ((x3 - 1j) * (x3 - 1j)) - 1
    return [F1, F3, F4, F5, F8, F9, F10, F11, F12, R1, R2]
