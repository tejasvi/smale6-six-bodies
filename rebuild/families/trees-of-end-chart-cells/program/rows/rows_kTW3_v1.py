NX = 10
NP = 3
PARAMS = ('S', 'q', 'E')
UNKNOWNS = ('f', 'g', 'g3', 'r', 'x', 'x3', 'b', 'c', 'w', 'mu')

def rows(y, par):
    f, g, g3, r, x, x3, b, c, w, mu = y
    S, q, E = par
    q2 = q * q
    q4 = q2 * q2
    q8 = q4 * q4
    q16 = q8 * q8
    q18 = q16 * q2
    q24 = q16 * q8
    q26 = q24 * q2
    q32 = q16 * q16
    q42 = q26 * q16
    q58 = q42 * q16
    q102 = (q58 * q42) * q2
    q150 = (q102 * q42) * (q4 * q2)
    S3 = (S * S) * S
    S6 = S3 * S3
    S9 = S6 * S3
    S12 = S6 * S6
    S15 = S12 * S3
    S18 = S9 * S9
    S24 = S12 * S12
    S33 = S18 * S15
    S36 = S18 * S18
    S72 = S36 * S36
    Esq = E * E
    Ecu = Esq * E
    tt = S12 + 0.375 * q16
    th = (q24 * S15) * tt
    k1 = th + 1.0
    m1t = 1.0 - th
    M2 = q16 * mu
    M3 = 1.0 - M2
    u2 = x + (q26 * S9) * b
    u3 = x3 + (q42 * S15) * c
    De = x - S6 * x3
    n2 = mu * g
    n3 = M3 * g3
    N = n3 + (q16 * S18) * n2
    H = g3 - S18 * g
    dl = (q42 * S15) * N
    D = f + dl
    C = D * g - q24 * S9
    x22 = x * x
    x33 = x3 * x3
    u22 = u2 * u2
    u33 = u3 * u3
    x23 = x22 * x
    x333 = x33 * x3
    u23 = u22 * u2
    u333 = u33 * u3
    SQ = u22 + S6 * (u3 * u2 + S6 * u33)
    SS = u2 + S6 * (u3 + x3)
    E2 = u22 + u2 * x + x22
    E3 = u33 + u3 * x3 + x33
    fH = f * H
    NH = N * H
    G = g * g3
    sz = Ecu * (S36)
    zw = (q102 * sz) * w
    zG = (q102 * sz) * G
    R23 = zw + 1.0
    qq = zG + 1.0
    k = Ecu * ((q150 * S72) * k1) - m1t * (D * f)
    fr = Esq * (f * r)
    ty = S6 * tt
    xs = x22 + S12 * x33
    return [1.0 + q16 * (mu * mu) - mu,
            1.0 - x23 * C,
            1.0 - x333 * (D * g3 - q24 * (S24 * S3)),
            q2 * (b * E2) + x23 * (u23 - ty) + u23 * (x23 - ty) - (q18 * S6) * (m1t * ((N * g) * (x23 * u23))),
            q18 * (c * (fH * (u23 * E3) + S6 * (k1 * SQ - De * SS))) - tt * (De * SQ + fH * (u23 * u333)) - q2 * (b * (S12 * (E2 * (x333 * C)) + S9 * (q24 * (tt * SQ) + q42 * (NH * (x333 * E2))) + (q42 * S15) * (c * SS))) - q18 * (NH * (x23 * x333)),
            f * b * (x + u2) + n3 * R23 - (q32 * S24) * (n2 * (x22 + x22)) - (q16 * S6) * (n3 * xs) - (q58 * S33) * fr,
            f * c * (x3 + u3) + n2 * R23 - (q16 * S6) * (n2 * xs) - 2.0 * (n3 * x33) - (q42 * S15) * fr,
            G * R23 + f * fr - N * ((q16 * S6) * (n2 * x22) + n3 * x33),
            r * r * r * (k * k) - k1 * k1,
            w * (3.0 + 3.0 * zw + zw * zw) * (qq * qq) + G * (2.0 + zG)]
