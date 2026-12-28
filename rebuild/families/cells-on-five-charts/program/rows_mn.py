"""Chart mn: the far side of S(c;a,b), s < 0, for all third masses, 0 and infinity included: parameters (t, x, e): tau = - t, x = sqrt(m_a / m_b), e = |s|^(-1/2), so q = m_T x = e^2 t, m_T = e^2 t / x (masses over m_c).
e = 0 (third mass 0, or m_a and m_b large), x = 0 and t = 0 are ordinary points. The unknown u' is replaced by U = a' u' + E0' l' (bounded; u' and E0' l' grow like 1 / e at fixed x).
Exact: + - * and Gaussian integers."""
NX = 11
NP = 3
PARAMS = ('t', 'x', 'e')


def rows(z_, p):
    t, x, e = p
    a, l, U, n, R, k, Q, D, y2, th, eta = z_
    e2 = e * e
    e3 = e2 * e
    ta2 = t * t
    ta3 = ta2 * t
    T3 = 0 - ta3                     # tau^3
    tp = 0 - (ta3 * e3)              # tau^3 / A
    tE = (ta2 * ta2) * e2          # tp c2'
    eA = e3
    eD = 0 - (t * e2)
    c5 = ta3
    t2 = ta2 * e2
    fT = 1
    T1 = 1 + T3
    w = x * x
    x3 = w * x
    w1 = 1 + w
    w0 = 1 - w
    w12 = w1 * w1
    w13 = w12 * w1
    h = (x3 - 1j) * eta            # 1 / (x^3 - i)
    E0 = (w * w12 * w0) * (eta * l)
    kap = (w13 * w12 * w0) * (eta * th)
    k5 = c5 * (x3 * w0 * w12) * eta             # tp K5
    g = a - tp * U + tE * E0                    # a (1 - tp u),  a u = U - E0l
    be1 = w1 * U
    b = g + tp * be1
    p2 = w1 * y2
    f2 = 1 - tp * p2
    f1 = 1 - tp * (w * y2) + tE * (w * D)       # 1 - tp p1
    ep = eA * (w * y2) - eD * (w * D)           # small factor times p1
    kk = k * k
    nn = n * n
    n3 = nn * n
    ab = a * b
    g2 = g * g
    a2 = a * a
    abg = ab * ab * g2
    g3 = g2 * g
    R3 = R * R * R
    TQ = t2 * (w * Q)
    lk = l * kk
    lkg = lk * g
    X5 = 2 * ab - k5
    f23 = f2 * f2 * f2
    e23 = p2 * (3 - tp * (p2 * (3 - tp * p2)))  # (1 - f2^3) / tp
    SS = b * b + b * g + g2
    wV = w0 * (fT * x3 + w13 * (th * (a * l)))
    F1 = Q * Q * Q * (wV * wV) + w12 * eta
    F3 = w0 * (1 - l * g) - tp * (w1 * x3 * h) * n3
    F4 = x3 * h * (n3 * R3 - 1) + 1 - R3 * (w0 * (l * U))
    F5 = kk * k - ab + k5
    kap = 0 - kap                     # times e^-3
    e2_p1 = e * (w * y2) - (0 - (t * (w * D)))   # e p1
    X4 = kap * (2 * (g * b) + 0 - (ta3 * kap))
    eU = e3 * U - eD * E0          # e^3 a u
    F8 = abg * (eU * T1 + a * (tp * (e * ((e2_p1 * e2_p1) * (3 - (1 - f1)))) - 3 * ep - 1)) + a2 * a * (f1 * f1 * f1) * X4 + 0 - ((x3 * w0 * w12) * eta * (X5 * g3 * T1))
    F9 = w1 * abg * (U - 3 * (a * y2) + tp * (b * (y2 * p2 * (3 - tp * p2))) - 3 * ((b - a) * y2)) - k5 * ((be1 * SS * f23 - e23 * g3) * (2 * (a * g) - k5) - 2 * (a * be1) * g3)
    F10 = w0 * (a - lk * (R * R - TQ)) + (b - a) + w1 * ((1 - f1) * a) - w * (tp * (y2 * b))
    tD = tE * D                                 # tau^3 (y2 - y1)
    be = b * (1 - w * (tp * y2))
    F11 = w0 * (lkg * (1 + nn * (w * TQ))) - (nn * ab) * (1 + w * w1 * tD) + w * (nn * (be * g))
    QL = w0 * (TQ * lkg)
    F12 = 2 * (D * (ab * kk) * g2) + w12 * eta * ((w * (be * g + QL - w1 * (ab * tD)) - ab) * (nn * (2 * QL + g * be)) - w0 * (be * (lkg * g)))
    R1 = th * th - T1
    R2 = eta * ((x3 - 1j) * (x3 - 1j)) - 1
    return [F1, F3, F4, F5, F8, F9, F10, F11, F12, R1, R2]
