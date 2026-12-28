NX = 10
NP = 3
PARAMS = ('V', 'q', 'z')
UNKNOWNS = ('f', 'g', 'g3', 'r', 'x', 'x3', 'b', 'c', 'w', 'mu')

def rows(y, par):
    f, g, g3, r, x, x3, b, c, w, mu = y
    V, q, z = par
    q2 = q * q
    q4 = q2 * q2
    q7 = (q4 * q2) * q
    q8 = q4 * q4
    q9 = q8 * q
    q12 = q8 * q4
    q16 = q8 * q8
    q19 = (q16 * q2) * q
    q20 = q16 * q4
    q24 = q16 * q8
    q25 = q24 * q
    q28 = q24 * q4
    q31 = q24 * q7
    q32 = q16 * q16
    q40 = q24 * q16
    q43 = q24 * q19
    q52 = q40 * q12
    q72 = q40 * q32
    q92 = q72 * q20
    q154 = (q92 * q52) * (q8 * q2)
    z2 = z * z
    z4 = z2 * z2
    z8 = z4 * z4
    z12 = z8 * z4
    z20 = z12 * z8
    z24 = z12 * z12
    z36 = z24 * z12
    z60 = z36 * z24
    th = (q43 * z12) * V
    k1 = th + 1.0
    m1t = 1.0 - th
    M2 = q16 * mu
    M3 = 1.0 - M2
    u2 = x + (q19 * z12) * b
    u3 = x3 + (q43 * z12) * c
    De = x - q8 * x3
    n3 = M3 * g3
    N = n3 + q40 * (mu * g)
    h = g3 - q24 * g
    dl = (q31 * z20) * N
    D = f + dl
    C = D * g - q19 * z12
    x22 = x * x
    x33 = x3 * x3
    u22 = u2 * u2
    u33 = u3 * u3
    x23 = x22 * x
    x333 = x33 * x3
    u23 = u22 * u2
    u333 = u33 * u3
    SQ = u22 + q8 * (u3 * u2 + q8 * u33)
    S3 = u2 + q8 * (u3 + x3)
    E2 = u22 + u2 * x + x22
    E3 = u33 + u3 * x3 + x33
    fh = f * h
    Nh = N * h
    G = g * g3
    zw = (q92 * z36) * w
    zG = (q92 * z36) * G
    R23 = zw + 1.0
    qq = zG + 1.0
    k = (q154 * z60) * k1 - m1t * (D * f)
    fr = f * r
    q25V = q25 * V
    n2 = mu * g
    return [1.0 + q16 * (mu * mu) - mu,
            q - x23 * C,
            q - x333 * (D * g3 - q43 * z12),
            q * (b * E2) + x23 * (u23 - q25V) + u23 * (x23 - q25V) - (q12 * z8) * (m1t * ((N * g) * (x23 * u23))),
            q12 * (c * (fh * (u23 * E3) + q9 * (k1 * SQ - De * S3)) - V * (q * (De * SQ) + fh * (u23 * u333)) - b * (E2 * (x333 * C) + (q20 * z12) * (V * SQ + q8 * (c * S3)) + (q7 * z20) * (Nh * (E2 * x333)))) - z8 * (Nh * (x23 * x333)),
            f * b * (x + u2) + n3 * R23 - z8 * (q52 * (n2 * (x22 + x22)) + q12 * (n3 * (x22 + q16 * x33))) - (q72 * z20) * fr,
            q12 * (f * c * (x3 + u3) + n2 * R23 - (q12 * z8) * (n2 * (x22 + q16 * x33)) - (q32 * z20) * fr) - 2.0 * (z8 * (n3 * x33)),
            q12 * (G * R23 + q * (f * fr) - (q12 * z8) * ((N * n2) * x22)) - z8 * ((N * n3) * x33),
            q * (r * r * r * (k * k)) - k1 * k1,
            w * (3.0 + 3.0 * zw + zw * zw) * (qq * qq) + G * (2.0 + zG)]
