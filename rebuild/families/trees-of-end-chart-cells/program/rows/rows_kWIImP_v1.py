NX = 10
NP = 3
PARAMS = ('s', 'q', 't2')
UNKNOWNS = ('f', 'g', 'h', 'r', 'a', 'd', 'b', 'c', 'w', 'mu')

def rows(y, par):
    f, g, h, r, a, d, b, c, w, mu = y
    s, q, t2 = par
    q2 = q * q
    q4 = q2 * q2
    p = q4 * q4
    p2 = p * p
    p3 = p2 * p
    q18 = p2 * q2
    q26 = p3 * q2
    q42 = (p3 * p2) * q2
    q58 = (p3 * p2) * (p2 * q2)
    q102 = ((p3 * p3) * (p3 * p3)) * (q4 * q2)
    q108 = ((p3 * p3) * (p3 * p3)) * (p * q4)
    s2 = s * s
    s4 = s2 * s2
    s7 = (s4 * s2) * s
    ms = t2 * s2
    tau = 1.0 - s2
    zA = s7 * (t2 * t2 * t2)
    sz = s2 * zA
    th = p3 * tau
    k1 = th + 1.0
    m1t = 1.0 - th
    M2 = p2 * mu
    M3 = 1.0 - M2
    x2 = 1.0 + s2 * a
    x3 = x2 + (ms * q2) * d
    u2 = x2 + (ms * q26) * b
    u3 = x3 + (ms * q42) * c
    g3 = g + (ms * q2) * h
    G = g * g3
    n2 = mu * g
    n3 = M3 * g3
    N = p2 * n2 + n3
    D = f + (ms * q42) * N
    x22 = x2 * x2
    x33 = x3 * x3
    u22 = u2 * u2
    u33 = u3 * u3
    x23 = x22 * x2
    x333 = x33 * x3
    u23 = u22 * u2
    u333 = u33 * u3
    SP = x33 + x3 * x2 + x22
    SQ = u33 + u3 * u2 + u22
    E2 = u22 + u2 * x2 + x22
    E3 = u33 + u3 * x3 + x33
    fh = f * h
    fr = f * r
    zw = (q102 * sz) * w
    zG = (q102 * sz) * G
    R23 = zw + 1.0
    qq = zG + 1.0
    k = (q42 * (q108 * sz)) * k1 - m1t * (D * f)
    m2g = (p2 * p2) * (n2 * x22)
    return [1.0 + p2 * (mu * mu) - mu,
            x23 * (p3 - D * g) + 1.0,
            d * SP + D * h * (x23 * x333),
            t2 * (q2 * (b * E2)) + x23 * (a + t2 * ((p2 * (q4 * q4 * q2)) * b)) * (u22 + u2 + 1.0) + u23 * a * (x22 + x2 + 1.0) - (0.0 - (u23 + x23)) - t2 * ((q18 * m1t) * ((N * g) * (x23 * u23))),
            tau * (d * SQ - fh * (u23 * u333)) + k1 * ((p2 * c - b) * SQ) + (ms * q2) * (d * (b * (x3 + u2 + x2) + p2 * (c * (u3 + x3 + u2))) + fh * (b * (x333 * E2) + p2 * (c * (u23 * E3)))) - (q18 * ms) * ((N * h) * (x23 * x333)),
            f * b * (x2 + u2) - (m2g + m2g + p2 * (n3 * (x22 + x33)) - n3 * R23 + q58 * (t2 * (s4 * fr))),
            f * c * (x3 + u3) - (p2 * (n2 * (x33 + x22)) + 2.0 * (n3 * x33) - n2 * R23 + q42 * (t2 * (s4 * fr))),
            2.0 * N * (p2 * (n2 * (a * (x2 + 1.0))) + n3 * ((a + t2 * (q2 * d)) * (x3 + 1.0))) + t2 * (2.0 * q2 * ((g * h) * (1.0 - 2.0 * M2) + (q2 * ms) * ((M3 * M3) * (h * h)))) + fr * ((q42 * ms) * N - (D + f)) - 2.0 * q102 * (G * (zA * w)),
            r * r * r * (k * k) - k1 * k1,
            w * (3.0 + 3.0 * zw + zw * zw) * (qq * qq) + G * (2.0 + zG)]

SCALE = (None, 0.0, -0.25, -3.0, -3.25, 0.375, -1.625, 1.75, 0.0, 0.75)
