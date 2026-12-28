"""Chart p: the zeros of chart q with a -> 0, scaled so that s = 0 (the surface S(0;2,3) itself) and x = 0 (masses to infinity) are ordinary points.
Parameters (s, x, q) as in chart q: x = sqrt(m2 / m3), q = m1 x, tau = s q. Unknowns = those of chart q scaled: a = s^3 a', l = l' / s^3, u = u' / s^3, n = n' / s, R = s R', k = s^2 k', Q, y1 = y1' / s^3, y2 = y2' / s^3, theta, eta.
Every equation of chart q is homogeneous in s under this scaling; the powers (0, 0, 0, 6, 18, 18, 3, 4, 13, 0, 0) of s are divided out. Exact: + - * and Gaussian integers."""
NX = 11
NP = 3
PARAMS = ('s', 'x', 'q')


def rows(z, p):
    s, x, q = p
    s3 = s * s * s
    q2 = q * q
    q3 = q2 * q
    t3 = s3 * q3
    a, l, u, n, R, k, Q, y1, y2, th, eta = z
    w = x * x
    x3 = w * x
    w1 = 1 + w
    w0 = 1 - w
    w12 = w1 * w1
    w13 = w12 * w1
    T = 1 + t3
    h = (x3 - 1j) * eta            # 1 / (x^3 - i)
    E0l = q * (w * w12 * w0) * (eta * l)
    K5 = (x3 * w0 * w12) * eta
    kap = (w13 * w12 * w0) * (eta * th)
    p1 = w * y1
    p2 = w1 * y2
    e1 = 1 - q3 * p1
    e2 = 1 - q3 * p2
    g = a * (1 - q3 * u)
    b1 = a * (w * u) + w1 * E0l
    b = a + q3 * b1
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
    TQ = q2 * (w * Q)
    lk = l * kk
    lkg = lk * g
    X4 = kap * (2 * (g * b) + q3 * kap)
    X5 = K5 * (2 * ab - q3 * K5)
    X2 = K5 * (2 * (a * g) - q3 * K5)
    wV = w0 * (x3 + w13 * (th * (a * l)))
    F1 = Q * Q * Q * (wV * wV) + w12 * eta
    F3 = w0 * (1 - l * g) - q3 * (w1 * x3 * h) * n3
    F4 = x3 * h * (n3 * R3 - 1) + 1 - R3 * (w0 * (l * (a * u) + E0l * l))
    F5 = kk * k - ab + q3 * K5
    F8 = a * abg * (u - s3 - 3 * p1 + t3 * u + q3 * (p1 * p1 * (3 - q3 * p1))) + a2 * a * (e1 * e1 * e1) * X4 + X5 * g3 * T
    F9 = w1 * abg * (a * (u - 3 * y2) + E0l + q3 * (b * (y2 * p2 * (3 - q3 * p2)) - 3 * (b1 * y2))) - (b2 * b * (e2 * e2 * e2) * X2 - X5 * g3)
    F10 = w0 * (a - lk * (R * R - TQ)) + q3 * (b1 + w1 * (p1 * a) - w * (y2 * b))
    E11 = w1 * y1 - u + w * (q3 * (u * y2)) - (1 + 2 * w) * y2
    F11 = w0 * (lkg * (1 + nn * (w * TQ)) - nn * ab) + nn * q3 * (w * ab) * E11
    dy = y2 - y1
    be = b * (1 - w * (q3 * y2))
    A1 = w0 * (TQ * lkg) - q3 * (w1 * (ab * dy))
    PP = nn * (3 * w0 * (TQ * lkg) - A1 + ab * (1 + q3 * E11))
    F12 = 2 * dy * (ab * kk) * g2 + q * w12 * eta * ((w * (be * g + A1) - ab) * PP - w0 * (be * (lkg * g)))
    R1 = th * th - T
    R2 = eta * ((x3 - 1j) * (x3 - 1j)) - 1
    return [F1, F3, F4, F5, F8, F9, F10, F11, F12, R1, R2]
