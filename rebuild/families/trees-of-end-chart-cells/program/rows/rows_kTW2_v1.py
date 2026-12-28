NX = 10
NP = 3
PARAMS = ('z', 'q', 'E')
UNKNOWNS = ('f', 'g', 'h', 'r', 'x', 'd', 'b', 'c', 'w', 'mu')

def rows(y, par):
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
