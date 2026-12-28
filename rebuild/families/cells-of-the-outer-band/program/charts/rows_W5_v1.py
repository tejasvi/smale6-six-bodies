"""rows_W5_v1.py): law W, second branch of regime VI: 1/m1 = al^2, m2^(-1/3) = (al up)^2, m2/m3 = (ka (al up)^5)^4, m0 = 1 (PLAN_v1.md, eighth part)."""
NX = 10
NP = 3
PARAMS = ('al', 'up', 'ka')


def rows(x, P):
    al, up, ka = P
    p, q, dl, n3, w0, w1, r12, r02, s01, R23 = x
    V = al * up
    V2 = V * V
    V4 = V2 * V2
    V6 = V4 * V2
    ka2 = ka * ka
    e2 = ka2 * (V6 * V4)
    e6 = e2 * (e2 * e2)
    U = up * up
    a6 = ((al * al) * (al * al)) * (U * (U * U))
    m = ka2 * dl - q
    z = V6 * ka2
    kV = ka2 * (V4 * V4)
    P3 = kV * (kV * kV)
    T = p * r02
    B = U * (m * r12)
    xx = m * n3
    yy = q * n3
    return [q - ((p + a6 * m) + e2 * n3),
            s01 * s01 * s01 * ((e6 + p * m) * (e6 + p * m)) - 1,
            r02 * r02 * r02 * ((e6 - p * q) * (e6 - p * q)) - 1,
            r12 * r12 * r12 * ((P3 - m * q) * (P3 - m * q)) - 1,
            R23 * R23 * R23 * ((1 - V6 * yy) * (1 - V6 * yy)) - 1,
            R23 * R23 * R23 * ((n3 * dl) * (2 + V6 * (xx - yy))) + (3 * (R23 * R23 * w1) + z * (3 * (R23 * (w1 * w1)) + z * (w1 * w1 * w1))) * ((1 + V6 * xx) * (1 + V6 * xx)),
            (R23 + e2 * w0) * (R23 + e2 * w0) * (R23 + e2 * w0) * ((1 + p * n3) * (1 + p * n3)) - 1,
            ((p * w0 + U * (m * w1)) - 2 * (n3 * R23)) - e2 * (T + B),
            ((n3 * w1 - q * r12) + V4 * (p * s01)) - V4 * (T + B),
            ((n3 * w0 - B) + a6 * (m * s01)) - (T + q * r02)]
