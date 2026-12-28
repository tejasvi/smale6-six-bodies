NX = 10
NP = 3
PARAMS = ('zt', 'eta', 'b')
UNKNOWNS = ('F', 'G2', 'H', 'r', 'a2', 'd3', 'b2', 'b3', 'W', 'p')

def rows(y, par):
    F, G2, H, r, a2, d3, b2, b3, W, p = y
    t0, eta, t2 = par
    A = t0 * t0
    A2 = A * A
    pp = p * p
    ppp = pp * p
    A3 = A2 * A
    zA = A3 * t0
    z9 = zA * A
    e = A
    e2 = eta * eta
    lamf = 0.69921875 + e2 * (2.42578125 + e2 * (0.17578125 * e2 - 1.42578125)) + A * (e2 * (t0 * (165.375 * e2 - 15.015625) - 33.58203125 * e2 - 6.09375) - 1.84765625)
    lam = lamf - t2
    th = ppp + A * lam
    M2 = 0.5 - 0.5 * eta
    M3 = 0.5 + 0.5 * eta
    P2 = p + A * a2
    P3 = P2 + e * d3
    Q2 = P2 + e * b2
    Q3 = P3 + e * b3
    G3 = G2 + e * H
    mg2 = M2 * G2
    mg3 = M3 * G3
    N = mg2 + mg3
    eN = e * N
    D = F + eN
    P22, P32, Q22, Q32 = P2 * P2, P3 * P3, Q2 * Q2, Q3 * Q3
    P23, P33, Q23, Q33 = P22 * P2, P32 * P3, Q22 * Q2, Q32 * Q3
    k1 = th + 1.0
    m1t = 1.0 - th
    G = G2 * G3
    zw = z9 * W
    R23 = zw + 1.0
    FR = F * r
    x7 = A2 * FR
    A2_ = mg2 * P22
    A3_ = mg3 * P32
    k = k1 * z9 - m1t * (D * F)
    q = z9 * G + 1.0
    return [4.0 * pp + eta * eta - 1.0,
            P23 * (1.0 - D * G2) + 1.0,
            d3 * (P32 + P3 * P2 + P22) + D * H * (P23 * P33),
            b2 * (Q22 + Q2 * P2 + P22) + P23 * (a2 + b2) * (Q22 + Q2 * p + pp) + Q23 * a2 * (P22 + P2 * p + pp) - lam * (Q23 + P23) - m1t * (N * G2) * (P23 * Q23),
            k1 * ((d3 + b3 - b2) * (Q32 + Q3 * Q2 + Q22)) + m1t * (F * H * (Q23 * Q33)),
            F * b2 * (P2 + Q2) - (A2_ + A2_ + mg3 * P22 + A3_ - mg3 * R23 + x7),
            F * b3 * (P3 + Q3) - (mg2 * P32 + A3_ + A3_ + A2_ - mg2 * R23 + x7),
            2.0 * N * (mg2 * (a2 * (P2 + p)) + mg3 * ((a2 + d3) * (P3 + p))) + 2.0 * pp * ((G2 * H * eta + e * (M3 * M3) * (H * H))) + (FR * (eN - (D + F))) - 2.0 * pp * G * (zA * W),
            r * r * r * (k * k) - k1 * k1,
            W * (3.0 + 3.0 * zw + zw * zw) * (q * q) + G * (2.0 + z9 * G)]
