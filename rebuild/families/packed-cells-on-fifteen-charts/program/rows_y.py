"""Chart y: the eleven equations near the surface S(0;1,3), for all masses: m_a = m1, m_b = m3, third mass m = m2 = 1 / (x y); y from 0 to about 1.2.
x = 0 (masses to infinity) is an ordinary point.
w = x^2 = m_a / m_b, m_a = (1 + w)^2 theta / x, m_b = m_a / w, theta^2 = 1 + tau^3, tau^3 = (m_a m_b)^3 / (m_a + m_b)^4 - 1, m = third mass. Exact: + - * and Gaussian integers.
Unknowns: 0 a, 1 l, 2 u, 3 n, 4 R, 5 k, 6 Q, 7 y1, 8 y2, 9 theta, 10 eta (eta (x^3 - i)^2 = 1). A second root comes close near s = tau / (m x) = 1/2."""
NX = 11
NP = 3
PARAMS = ('tau', 'x', 'y')


def rows(z, p):
    tau, x, y = p
    t2 = tau * tau
    t3 = t2 * tau
    yy = y * y
    c2 = t3 * yy                   # tau^3 y^2
    c3 = c2 * y                    # tau^3 y^3 = s^3
    a, l, u, n, R, k, Q, y1, y2, th, eta = z
    w = x * x
    x3 = w * x
    w1 = 1 + w
    w0 = 1 - w
    w12 = w1 * w1
    w13 = w12 * w1
    T = 1 + t3
    h = (x3 - 1j) * eta            # 1 / (x^3 - i)
    E0 = c2 * (w * w12 * w0) * eta
    K5 = c3 * (x3 * w0 * w12) * eta
    kap = c3 * (w13 * w12 * w0) * (eta * th)
    p1 = w * y1
    p2 = w1 * y2
    e1 = 1 - t3 * p1
    e2 = 1 - t3 * p2
    g = a * (1 - t3 * u)
    b1 = a * (w * u) + w1 * (E0 * l)
    b = a + t3 * b1
    kk = k * k
    nn = n * n
    n3 = nn * n
    ab = a * b
    g2 = g * g
    b2 = b * b
    a2 = a * a
    abg = a2 * b2 * g2             # a^2 b^2 g^2
    g3 = g2 * g
    R3 = R * R * R
    TQ = t2 * (w * Q)              # tau^2 ga q1
    lk = l * kk
    lkg = lk * g
    X4 = kap * (2 * (g * b) + t3 * kap)
    X5 = K5 * (2 * ab - t3 * K5)
    X2 = K5 * (2 * (a * g) - t3 * K5)
    wV = w0 * (x3 + w13 * (th * (a * l)))
    F1 = Q * Q * Q * (wV * wV) + w12 * eta
    F3 = w0 * (1 - l * g) - t3 * (w1 * x3 * h) * n3
    F4 = x3 * h * (n3 * R3 - 1) + 1 - R3 * (w0 * (l * (a * u + E0 * l)))
    F5 = kk * k - ab + t3 * K5
    F8 = a * abg * (u - 1 - 3 * p1 + t3 * (u + p1 * p1 * (3 - t3 * p1))) + a2 * a * (e1 * e1 * e1) * X4 + X5 * g3 * T
    F9 = w1 * abg * (a * (u - 3 * y2) + E0 * l + t3 * (b * (y2 * p2 * (3 - t3 * p2)) - 3 * (b1 * y2))) - (b2 * b * (e2 * e2 * e2) * X2 - X5 * g3)
    F10 = w0 * (a - lk * (R * R - TQ)) + t3 * (b1 + w1 * (p1 * a) - w * (y2 * b))
    E11 = w1 * y1 - u + w * (t3 * (u * y2)) - (1 + 2 * w) * y2
    F11 = w0 * (lkg * (1 + nn * (w * TQ)) - nn * ab) + nn * t3 * (w * ab) * E11
    dy = y2 - y1
    be = b * (1 - w * (t3 * y2))
    A1 = w0 * (TQ * lkg) - t3 * (w1 * (ab * dy))
    PP = nn * (3 * w0 * (TQ * lkg) - A1 + ab * (1 + t3 * E11))
    F12 = 2 * dy * (ab * kk) * g2 + c2 * w12 * eta * ((w * (be * g + A1) - ab) * PP - w0 * (be * (lkg * g)))
    R1 = th * th - T
    R2 = eta * ((x3 - 1j) * (x3 - 1j)) - 1
    return [F1, F3, F4, F5, F8, F9, F10, F11, F12, R1, R2]
