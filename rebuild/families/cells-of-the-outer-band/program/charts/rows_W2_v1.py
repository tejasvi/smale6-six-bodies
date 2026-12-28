"""rows_W2_v1.py): law W, regime V, m2/m3 between m1^-3 and m1^-10: x = X^3, A = 1/m1 = x y, m2/m3 = x^3 y^10 (PLAN_v1.md)."""
NX = 10
NP = 3
PARAMS = ('X', 'y', 'u')


def rows(x, P):
    X, y, u = P
    p, q, n1, n3, w0, w1, r12, r02, s01, R23 = x
    X2 = X * X
    xx = X2 * X
    y2 = y * y
    y3 = y2 * y
    y5 = y3 * y2
    m = xx * y3
    l = xx * y5
    u2 = u * u
    ux = u2 * (xx * xx)
    x13 = n1 * n3
    y23 = (ux * u) * (q * n3)
    y12 = (y5 * y5) * y2
    x3 = xx * (xx * xx)
    P1 = ((u2 * u) * (x3 * x3)) * (y12 * y3) + p * n1
    P2 = (x3 * xx) * (y12 * y3) - p * q
    P3 = x3 * y12 - n1 * q
    R03 = R23 + l * w0
    T = X2 * (p * r02)
    B = n1 * r12
    return [q - ((p + y2 * n1) + l * n3),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P3 * P3) - 1,
            R23 * R23 * R23 * ((1 - m * y23) * (1 - m * y23)) - 1,
            R23 * R23 * R23 * ((x13 + y23) * (2 + m * (x13 - y23))) + (3 * (R23 * R23 * w1) + m * (3 * (R23 * (w1 * w1)) + m * (w1 * w1 * w1))) * ((1 + m * x13) * (1 + m * x13)),
            R03 * R03 * R03 * ((1 + p * n3) * (1 + p * n3)) - 1,
            ((p * w0 + n1 * w1) - 2 * (n3 * R23)) - l * (T + B),
            ((n3 * w1 - q * r12) + (ux * y2) * (p * s01)) - y2 * (T + B),
            ((n3 * w0 - B) + (ux * y2) * (n1 * s01)) - (T + X2 * (q * r02))]
