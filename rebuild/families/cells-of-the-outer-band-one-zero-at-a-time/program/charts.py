"""charts.py: the ten equations of the four charts of the band, rows(x, P): x = the ten unknowns, P = the three parameters of the chart"""


def rows_b2(x, P):
    X, y, u = P
    p, n1, n3, w, s01, r02, r12, R13, R23, sg = x
    X2 = X * X
    v = u * (X2 * X * y)
    e2 = y * y
    e3 = e2 * y
    v2 = v * v
    v3 = v2 * v
    q = p + e2 * sg
    P0 = p * r02
    N1 = 1 * n1
    com = e2 * (X2 * P0 + N1 * r12)
    P1 = v3 * e3 + n1 * p
    P2 = X2 * X * (e3 * e3) - p * q
    P4 = e3 - n1 * q
    R3 = e2 * w + R23
    xx = p * n3
    yy = v3 * (q * n3)
    return [sg - (n3 + N1),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P4 * P4) - 1,
            R13 * R13 * R13 * ((1 + X2 * X * (e3 * e2) * (n1 * n3)) * (1 + X2 * X * (e3 * e2) * (n1 * n3))) - 1,
            R23 * R23 * R23 * ((1 - e2 * yy) * (1 - e2 * yy)) - 1,
            R23 * R23 * R23 * ((xx + yy) * (2 + e2 * (xx - yy))) + (3 * (R23 * R23 * w) + e2 * (3 * (R23 * (w * w)) + e2 * (w * w * w))) * ((1 + e2 * xx) * (1 + e2 * xx)),
            n3 * w - X2 * ((p + q) * r02) - N1 * (r12 - v2 * s01),
            (p * w + N1 * (R13 - R23)) - 2 * (n3 * R23) - com,
            (p * (v2 * s01) - q * r12) + n3 * (R13 - R23) - com]


def rows_b3(x, P):
    A, t, u = P
    p, n1, n3, w, s01, r02, r12, R13, R23, sg = x
    e = t * A
    v = u * A
    e2 = e * e
    e3 = e2 * e
    v2 = v * v
    v3 = v2 * v
    q = p + e2 * sg
    P0 = p * r02
    N1 = t * n1
    com = e2 * (P0 + N1 * r12)
    P1 = v3 * e3 + n1 * p
    P2 = e3 * e3 - p * q
    P4 = e3 - n1 * q
    R3 = e2 * w + R23
    xx = p * n3
    yy = v3 * (q * n3)
    return [sg - (n3 + N1),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P4 * P4) - 1,
            R13 * R13 * R13 * ((1 + e3 * e2 * (n1 * n3)) * (1 + e3 * e2 * (n1 * n3))) - 1,
            R23 * R23 * R23 * ((1 - e2 * yy) * (1 - e2 * yy)) - 1,
            R23 * R23 * R23 * ((xx + yy) * (2 + e2 * (xx - yy))) + (3 * (R23 * R23 * w) + e2 * (3 * (R23 * (w * w)) + e2 * (w * w * w))) * ((1 + e2 * xx) * (1 + e2 * xx)),
            n3 * w - ((p + q) * r02) - N1 * (r12 - v2 * s01),
            (p * w + N1 * (R13 - R23)) - 2 * (n3 * R23) - com,
            (p * (v2 * s01) - q * r12) + n3 * (R13 - R23) - com]


def rows_c2(x, P):
    X, y, u = P
    p, n1, n3, w, s01, r02, r12, R13, R23, sg = x
    X2 = X * X
    v = u * (X2 * X * y)
    e2 = y * y
    e3 = e2 * y
    v2 = v * v
    v3 = v2 * v
    q = p + e2 * sg
    P0 = p * r02
    N1 = 1 * n1
    com = e2 * (X2 * P0 + N1 * r12)
    P1 = v3 * e3 + n1 * p
    P2 = X2 * X * (e3 * e3) - p * q
    P4 = e3 - n1 * q
    R3 = e2 * w + R23
    xx = p * n3
    yy = v3 * (q * n3)
    return [sg - (n3 + N1),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P4 * P4) - 1,
            R13 * R13 * R13 * ((1 + X2 * X * e3 * (n1 * n3)) * (1 + X2 * X * e3 * (n1 * n3))) - 1,
            R23 * R23 * R23 * ((1 - yy) * (1 - yy)) - 1,
            R3 * R3 * R3 * ((1 + xx) * (1 + xx)) - 1,
            n3 * w - X2 * ((p + q) * r02) - N1 * (r12 - v2 * s01),
            (p * w + N1 * (R13 - R23)) - 2 * (n3 * R23) - com,
            (p * (v2 * s01) - q * r12) + n3 * (R13 - R23) - com]


def rows_c3(x, P):
    A, t, u = P
    p, n1, n3, w, s01, r02, r12, R13, R23, sg = x
    e = t * A
    v = u * A
    e2 = e * e
    e3 = e2 * e
    v2 = v * v
    v3 = v2 * v
    q = p + e2 * sg
    P0 = p * r02
    N1 = t * n1
    com = e2 * (P0 + N1 * r12)
    P1 = v3 * e3 + n1 * p
    P2 = e3 * e3 - p * q
    P4 = e3 - n1 * q
    R3 = e2 * w + R23
    xx = p * n3
    yy = v3 * (q * n3)
    return [sg - (n3 + N1),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P4 * P4) - 1,
            R13 * R13 * R13 * ((1 + e3 * (n1 * n3)) * (1 + e3 * (n1 * n3))) - 1,
            R23 * R23 * R23 * ((1 - yy) * (1 - yy)) - 1,
            R3 * R3 * R3 * ((1 + xx) * (1 + xx)) - 1,
            n3 * w - ((p + q) * r02) - N1 * (r12 - v2 * s01),
            (p * w + N1 * (R13 - R23)) - 2 * (n3 * R23) - com,
            (p * (v2 * s01) - q * r12) + n3 * (R13 - R23) - com]


ROWS = dict(b2=rows_b2, b3=rows_b3, c2=rows_c2, c3=rows_c3)
