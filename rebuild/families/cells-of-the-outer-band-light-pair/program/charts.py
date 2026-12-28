"""charts.py: the ten equations in the six charts of the outer band in which the two light bodies come close to each other.  rows(x, P): x = the ten unknowns, P = the three parameters of the chart.
The masses are 1, m1, m2, m3; A = 1 / m1, C = m2 / m3; ep is the small number by which the light pair is close.  The order of the operations is part of the data: another order gives other last digits."""


def common(A, ep, x):
    """what all charts begin with"""
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23 = x
    e3 = ep * ep * ep
    D1 = D0 + ep * sg
    return D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1


def rest(A, x, D1, K2, K3, ep):
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23 = x
    return [(K2 * w2 + K3 * w3) - (D0 + D1) * rh,
            ((D0 * w2 - 2 * (K2 * R12)) + K3 * ((R23 - R12) - R13)) - ep * (D0 * rh),
            ((D0 * w3 - 2 * (K3 * R13)) + K2 * ((R23 - R13) - R12)) - ep * (D0 * rh)]


def L1(x, P):
    A, C, e = P
    ep = 1 * e
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1 = common(A, ep, x)
    K2 = C * D2
    K3 = 1 * D3
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = e3 - D0 * D1
    Q2 = R12 + ep * w2
    Q3 = R13 + ep * w3
    return [sg - (K2 + K3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - y2) * (1 - y2)) - 1,
            R13 * R13 * R13 * ((1 - y3) * (1 - y3)) - 1,
            R23 * R23 * R23 * ((1 + e3 * A * (D2 * D3)) * (1 + e3 * A * (D2 * D3))) - 1,
            Q2 * Q2 * Q2 * ((1 + x2) * (1 + x2)) - 1,
            Q3 * Q3 * Q3 * ((1 + x3) * (1 + x3)) - 1] + rest(A, x, D1, K2, K3, ep)


def L3I(x, P):
    A, C, s = P
    ep = s * C
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1 = common(A, ep, x)
    K2 = 1 * D2
    K3 = s * D3
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = e3 - D0 * D1
    Q2 = R12 + ep * w2
    return [sg - (K2 + K3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - y2) * (1 - y2)) - 1,
            R13 * R13 * R13 * ((1 - ep * y3) * (1 - ep * y3)) - 1,
            R23 * R23 * R23 * ((1 + (e3 * ep) * A * (D2 * D3)) * (1 + (e3 * ep) * A * (D2 * D3))) - 1,
            Q2 * Q2 * Q2 * ((1 + x2) * (1 + x2)) - 1,
            R13 * R13 * R13 * ((x3 + y3) * (2 + ep * (x3 - y3))) + (3 * (R13 * R13 * w3) + ep * (3 * (R13 * (w3 * w3)) + ep * (w3 * w3 * w3))) * ((1 + ep * x3) * (1 + ep * x3))] + rest(A, x, D1, K2, K3, ep)


def L3a(x, P):
    A, e, s = P
    ep = 1 * e
    C = s * e
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1 = common(A, ep, x)
    K2 = 1 * D2
    K3 = 1 * D3
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = e3 - D0 * D1
    Q2 = R12 + ep * w2
    return [sg - (K2 + K3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - y2) * (1 - y2)) - 1,
            R13 * R13 * R13 * ((1 - C * y3) * (1 - C * y3)) - 1,
            R23 * R23 * R23 * ((1 + (e3 * A) * C * (D2 * D3)) * (1 + (e3 * A) * C * (D2 * D3))) - 1,
            Q2 * Q2 * Q2 * ((1 + x2) * (1 + x2)) - 1,
            s * (R13 * R13 * R13 * ((x3 + y3) * (2 + C * (x3 - y3)))) + (3 * (R13 * R13 * w3) + ep * (3 * (R13 * (w3 * w3)) + ep * (w3 * w3 * w3))) * ((1 + C * x3) * (1 + C * x3))] + rest(A, x, D1, K2, K3, ep)


def L3b(x, P):
    A, f, t = P
    ep = 1 * f
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1 = common(A, ep, x)
    K2 = t * D2
    K3 = 1 * D3
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = e3 - D0 * D1
    Q2 = R12 + ep * w2
    return [sg - (K2 + K3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - y2) * (1 - y2)) - 1,
            R13 * R13 * R13 * ((1 - f * y3) * (1 - f * y3)) - 1,
            R23 * R23 * R23 * ((1 + (e3 * f) * A * (D2 * D3)) * (1 + (e3 * f) * A * (D2 * D3))) - 1,
            Q2 * Q2 * Q2 * ((1 + x2) * (1 + x2)) - 1,
            R13 * R13 * R13 * ((x3 + y3) * (2 + f * (x3 - y3))) + (3 * (R13 * R13 * w3) + ep * (3 * (R13 * (w3 * w3)) + ep * (w3 * w3 * w3))) * ((1 + f * x3) * (1 + f * x3))] + rest(A, x, D1, K2, K3, ep)


def L3c(x, P):
    A, C, q = P
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23 = x
    q2 = q * q
    q3 = q2 * q
    C2 = C * C
    C3 = C2 * C
    f3 = q3 * C3
    D1 = D0 + C * sg
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = f3 - D0 * D1
    zz = ((A * C) * f3) * (D2 * D3)
    Q2 = R12 + C * w2
    qr = q2 * rh
    return [sg - (D2 + D3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - y2) * (1 - y2)) - 1,
            R13 * R13 * R13 * ((1 - C * y3) * (1 - C * y3)) - 1,
            R23 * R23 * R23 * ((1 + zz) * (1 + zz)) - 1,
            Q2 * Q2 * Q2 * ((1 + x2) * (1 + x2)) - 1,
            R13 * R13 * R13 * ((x3 + y3) * (2 + C * (x3 - y3))) + (3 * (R13 * R13 * w3) + C * (3 * (R13 * (w3 * w3)) + C * (w3 * w3 * w3))) * ((1 + C * x3) * (1 + C * x3)),
            (D2 * w2 + D3 * w3) - (D0 + D1) * qr,
            ((D0 * w2 - 2 * (D2 * R12)) + D3 * ((R23 - R12) - R13)) - C * (D0 * qr),
            ((D0 * w3 - 2 * (D3 * R13)) + D2 * ((R23 - R13) - R12)) - C * (D0 * qr)]


def L4(x, P):
    A, f, C = P
    ep = 1 * f
    D0, sg, D2, D3, rh, w2, w3, R12, R13, R23, e3, D1 = common(A, ep, x)
    K2 = C * D2
    K3 = 1 * D3
    x2 = D0 * D2
    y2 = A * (D1 * D2)
    x3 = D0 * D3
    y3 = A * (D1 * D3)
    P1 = e3 - D0 * D1
    return [sg - (K2 + K3),
            rh * rh * rh * (P1 * P1) - 1,
            R12 * R12 * R12 * ((1 - f * y2) * (1 - f * y2)) - 1,
            R13 * R13 * R13 * ((1 - f * y3) * (1 - f * y3)) - 1,
            R23 * R23 * R23 * ((1 + (e3 * (f * f)) * A * (D2 * D3)) * (1 + (e3 * (f * f)) * A * (D2 * D3))) - 1,
            R12 * R12 * R12 * ((x2 + y2) * (2 + f * (x2 - y2))) + (3 * (R12 * R12 * w2) + ep * (3 * (R12 * (w2 * w2)) + ep * (w2 * w2 * w2))) * ((1 + f * x2) * (1 + f * x2)),
            R13 * R13 * R13 * ((x3 + y3) * (2 + f * (x3 - y3))) + (3 * (R13 * R13 * w3) + ep * (3 * (R13 * (w3 * w3)) + ep * (w3 * w3 * w3))) * ((1 + f * x3) * (1 + f * x3))] + rest(A, x, D1, K2, K3, ep)


ROWS = dict(L1=L1, L3I=L3I, L3a=L3a, L3b=L3b, L3c=L3c, L4=L4)
