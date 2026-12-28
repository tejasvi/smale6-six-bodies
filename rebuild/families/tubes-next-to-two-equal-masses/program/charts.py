"""charts.py: the equations of the charts, ten polynomials in ten complex unknowns and three real parameters.  Only sums, products
and differences, in the order in which the numbers of the files were computed (the last digits hang on the order)."""


def TC2(y, par):
    """near m1 = 1, away from the escape: parameters Y, q, z with p = q^8, T = p^3 Y z^12, 1 / m = q^80 z^28;
    unknowns f, g, h, r, x, d, b, c, w, mu, distances scaled by p z^4"""
    f, g, h, r, x, d, b, c, w, mu = y
    q = par[1]
    z = par[2]
    Y = par[0]
    q2 = q * q
    q4 = q2 * q2
    p = q4 * q4
    p2 = p * p
    p3 = p2 * p
    q24 = p3
    q40 = p3 * p2
    q48 = p3 * p3
    q56 = q48 * p
    q96 = q48 * q48
    q144 = q96 * q48
    z2 = z * z
    z4 = z2 * z2
    z8 = z4 * z4
    z12 = z8 * z4
    z20 = z12 * z8
    z24 = z12 * z12
    z36 = z24 * z12
    z60 = z36 * z24
    th = p3 * (Y * z12)
    k1 = th + 1.0
    m1t = 1.0 - th
    M2 = p2 * mu
    M3 = 1.0 - M2
    x3 = x + d
    u2 = x + (q24 * z12) * b
    u3 = x3 + (q40 * z12) * c
    g3 = g + h
    G = g * g3
    n2 = mu * g
    n3 = M3 * g3
    N = p2 * n2 + n3
    dl = (q40 * z20) * N
    D = f + dl
    x22 = x * x
    x33 = x3 * x3
    u22 = u2 * u2
    u33 = u3 * u3
    x23 = x22 * x
    x333 = x33 * x3
    u23 = u22 * u2
    u333 = u33 * u3
    SP = x33 + x3 * x + x22
    SQ = u33 + u3 * u2 + u22
    E2 = u22 + u2 * x + x22
    E3 = u33 + u3 * x3 + x33
    S3 = u3 + x3 + u2
    fh = f * h
    fr = f * r
    C = D * g - z12 * p3
    zw = (q96 * z36) * w
    zG = (q96 * z36) * G
    R23 = zw + 1.0
    qq = zG + 1.0
    k = (q144 * z60) * k1 - m1t * (D * f)
    xr = z20 * fr
    return [1.0 + p2 * (mu * mu) - mu,
            1.0 - x23 * C,
            d * SP + D * h * (x23 * x333),
            b * E2 + x23 * (u23 - Y) + u23 * (x23 - Y) - (p2 * z8) * (m1t * (N * g) * (x23 * u23)),
            Y * (d * SQ - fh * (u23 * u333)) + (p2 * c) * (k1 * SQ + d * S3 + fh * (u23 * E3)) - b * (th * SQ + E2 * (x333 * C) + (q40 * z12) * c * S3 + (dl * h) * (E2 * x333)) - (p2 * z8) * (N * h) * (x23 * x333),
            f * b * (x + u2) + n3 * R23 - z8 * ((p2 * p2) * (n2 * (x22 + x22)) + p2 * (n3 * (x22 + x33))) - q56 * xr,
            f * c * (x3 + u3) + n2 * R23 - z8 * (p2 * (n2 * (x33 + x22)) + 2.0 * (n3 * x33)) - q40 * xr,
            G * R23 + f * fr - z8 * (N * (M2 * (g * x22) + M3 * (g3 * x33))),
            r * r * r * (k * k) - k1 * k1,
            w * (3.0 + 3.0 * zw + zw * zw) * (qq * qq) + G * (2.0 + zG)]


def TV2(y, par):
    """at m1 = 1: parameters V, q, z with p = q^8, T = p^3 q^19 V z^12, 1 / m = q^80 z^28;
    unknowns f, g, g3, r, x, x3, b, c, w, mu"""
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


def TW2(y, par):
    """near m1 = 1, down to the escape: parameters z, q, E with p = q^8, T = p^3 z^12, 1 / m = q^80 E^2 z^28;
    unknowns f, g, h, r, x, d, b, c, w, mu, distances scaled by p z^4"""
    f, g, h, r, x, d, b, c, w, mu = y
    q = par[1]
    z = par[0]
    E = par[2]
    q2 = q * q
    q4 = q2 * q2
    p = q4 * q4
    p2 = p * p
    p3 = p2 * p
    q24 = p3
    q40 = p3 * p2
    q48 = p3 * p3
    q56 = q48 * p
    q96 = q48 * q48
    q144 = q96 * q48
    z2 = z * z
    z4 = z2 * z2
    z8 = z4 * z4
    z12 = z8 * z4
    z20 = z12 * z8
    z24 = z12 * z12
    z36 = z24 * z12
    z60 = z36 * z24
    th = p3 * z12
    k1 = th + 1.0
    m1t = 1.0 - th
    M2 = p2 * mu
    M3 = 1.0 - M2
    x3 = x + E * (d)
    u2 = x + E * ((q24 * z12) * b)
    u3 = x3 + E * ((q40 * z12) * c)
    g3 = g + E * (h)
    G = g * g3
    n2 = mu * g
    n3 = M3 * g3
    N = p2 * n2 + n3
    dl = E * ((q40 * z20) * N)
    D = f + dl
    x22 = x * x
    x33 = x3 * x3
    u22 = u2 * u2
    u33 = u3 * u3
    x23 = x22 * x
    x333 = x33 * x3
    u23 = u22 * u2
    u333 = u33 * u3
    SP = x33 + x3 * x + x22
    SQ = u33 + u3 * u2 + u22
    E2 = u22 + u2 * x + x22
    E3 = u33 + u3 * x3 + x33
    S3 = u3 + x3 + u2
    fh = f * h
    fr = f * r
    C = D * g - z12 * p3
    Ec = E * (E * E)
    zw = (q96 * z36) * (Ec * w)
    zG = (q96 * z36) * (Ec * G)
    R23 = zw + 1.0
    qq = zG + 1.0
    k = (q144 * z60) * (Ec * k1) - m1t * (D * f)
    xr = z20 * E * (fr)
    return [1.0 + p2 * (mu * mu) - mu,
            1.0 - x23 * C,
            d * SP + D * h * (x23 * x333),
            E * (b * E2) + x23 * (u23 - 1.0) + u23 * (x23 - 1.0) - (p2 * z8) * (m1t * E * ((N * g) * (x23 * u23))),
            d * SQ - fh * (u23 * u333) + (p2 * c) * (k1 * SQ + E * (d * S3 + fh * (u23 * E3))) - b * (th * SQ + E2 * (x333 * C) + (q40 * z12) * E * (c * S3) + E * ((dl * h) * (E2 * x333))) - (p2 * z8) * E * ((N * h) * (x23 * x333)),
            f * b * (x + u2) + n3 * R23 - z8 * ((p2 * p2) * (n2 * (x22 + x22)) + p2 * (n3 * (x22 + x33))) - q56 * xr,
            f * c * (x3 + u3) + n2 * R23 - z8 * (p2 * (n2 * (x33 + x22)) + 2.0 * (n3 * x33)) - q40 * xr,
            G * R23 + f * fr - z8 * (N * (M2 * (g * x22) + M3 * (g3 * x33))),
            r * r * r * (k * k) - k1 * k1,
            w * (3.0 + 3.0 * zw + zw * zw) * (qq * qq) + G * (2.0 + zG)]


def TC3(y, par):
    """near m1 = 1, away from the escape, second class: parameters Y, q, S with p = q^8, T = p^3 Y S^15 (S^12 + 3/8 p^2),
    1 / m = q^84 S^30; unknowns f, g, g3, r, x, x3, b, c, w, mu, distances scaled by p S^3 and p S^9"""
    f, g, g3, r, x, x3, b, c, w, mu = y
    Y, q, S = par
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
    tt = Y * (S12 + 0.375 * q16)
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
    sz = S36
    zw = (q102 * sz) * w
    zG = (q102 * sz) * G
    R23 = zw + 1.0
    qq = zG + 1.0
    k = (q150 * S72) * k1 - m1t * (D * f)
    fr = f * r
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


def TW3(y, par):
    """near m1 = 1, down to the escape, second class: parameters S, q, E with p = q^8, T = p^3 S^15 (S^12 + 3/8 p^2),
    1 / m = q^84 E^3 S^30; unknowns f, g, g3, r, x, x3, b, c, w, mu, distances scaled by p S^3 and p S^9"""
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


CHART = dict(TC2=TC2, TV2=TV2, TW2=TW2, TC3=TC3, TW3=TW3)
