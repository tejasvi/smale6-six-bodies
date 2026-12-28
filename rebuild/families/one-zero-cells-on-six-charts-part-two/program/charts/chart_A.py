"""chart A: chart Q at the corner rho1 -> 1, rho2/rho3 -> 0.

Parameters k, sg, g with sg^6 = (rho1 - 1) + (rho2/rho3)^(1/3), (rho2/rho3)^(1/6) = sg^3 g, rho1 - 1 = sg^6 (1 - g^2).  With s = sg^2 the unknowns of chart Q are
  e1 = -e0 + s^3 dl,  w2 = s^3 W2p,  rho02 = R02p / s^2,  rho12 = rho02 + s Dp,  x13 = 2 x23 + s^3 xi;  e0, w3, rho, R03, x23 stay.
The equations are those of chart Q, combined and divided by powers of s (exactly).  Only + - *."""


def rows(y, p):
    e0, dl, W2p, w3, rho, R02p, R03, Dp, xi, x23 = y
    k, sg, g = p[0], p[1], p[2]
    s = sg * sg
    s2 = s * s
    S6 = s2 * s                      # s^3 = sg^6
    g2 = g * g
    h = S6 * g2                      # kap^2
    h3 = h * (h * h)
    c6 = S6 * (S6 * (g2 * (g2 * g2)))  # h^3 / s^3
    mu = S6 * (1.0 - g2)
    m1 = 1.0 + mu
    k2 = k * k
    k3 = k2 * k
    e1 = S6 * dl - e0
    v = e0 * w3
    a = R03
    a2 = a * a
    a3 = a2 * a
    x13 = 2.0 * x23 + S6 * xi
    U5 = e1 * w3                     # m1 u  (u = n e1 w3)
    U6 = k3 * (S6 * (W2p * w3))      # m1 u2 (u2 = n k^3 w2 w3)
    t01 = e0 * e1 + h3 * k3
    t3 = 1.0 + h * v
    # row 4 combination
    Pq = Dp * (3.0 * (R02p * R02p) + S6 * (3.0 * (R02p * Dp) + S6 * (Dp * Dp)))
    Aa = e1 * W2p + m1 * c6
    Sq = (dl + (1.0 - g2) * e0) * W2p + 2.0 * (m1 * (S6 * (g2 * (g2 * g2))))
    Dq = (e1 - m1 * e0) * W2p
    R3 = R02p * (R02p * R02p)
    # rows 5 and 6
    q5 = m1 + h * U5
    q6 = m1 + h * U6
    M6 = a3 * (2.0 * (m1 * (U6 - m1 * v)) + h * (U6 * U6 - m1 * m1 * (v * v))) + \
        (3.0 * (a2 * x23) + h * (3.0 * (a * (x23 * x23))) + (h * h) * (x23 * (x23 * x23))) * (q6 * q6)
    A5 = a3 * (2.0 * (m1 * (w3 * (dl + (1.0 - g2) * e0 - 2.0 * (k3 * W2p)))) + g2 * (U5 * U5 - 2.0 * (U6 * U6) + m1 * m1 * (v * v))) + \
        3.0 * (a2 * (2.0 * (x23 * (g2 * ((U5 - U6) * (2.0 * m1 + h * (U5 + U6))))) + xi * (q5 * q5))) + \
        3.0 * (a * (g2 * ((x13 * x13) * (q5 * q5) - 2.0 * ((x23 * x23) * (q6 * q6))))) + \
        h * (g2 * ((x13 * (x13 * x13)) * (q5 * q5) - 2.0 * ((x23 * (x23 * x23)) * (q6 * q6))))
    return [dl + W2p + g2 * w3,
            rho * (rho * rho) * (t01 * t01) - 1.0,
            R3 * ((e0 * W2p + c6) * (e0 * W2p + c6)) - 1.0,
            a3 * (t3 * t3) - 1.0,
            R3 * (Dq * Sq) + Pq * (Aa * Aa),
            A5,
            M6,
            k2 * (rho * (2.0 * e0 - S6 * dl)) + S6 * (s * (W2p * Dp)) + w3 * x13,
            s2 * (k2 * (rho * dl) + w3 * xi) + S6 * (W2p * Dp) - 2.0 * ((dl - W2p) * R02p + e1 * Dp),
            e1 * x13 + S6 * (W2p * x23) - 2.0 * (a * w3) - h * (k2 * (e1 * rho)) - h * (s * (W2p * R02p))]
