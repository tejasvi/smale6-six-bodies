"""rows_W4_v1.py): law W, regime VI, m2/m3 below m2^(-10/3): A = 1/m1 = al^2, V = al up, m2^(-1/3) = V^2, m2/m3 = (ka V^5)^4 (PLAN_v1.md)."""
NX = 10
NP = 3
PARAMS = ('al', 'up', 'ka')


def rows(x, P):
    al, up, ka = P
    p, q, n1, n3, w0, w1, r12, r02, s01, R23 = x
    V = al * up
    V2 = V * V
    V4 = V2 * V2
    V6 = V4 * V2
    ka2 = ka * ka
    ka3 = ka2 * ka
    l = ka2 * (V6 * V4)
    K = ka * (up * up)
    c0 = (al * al) * (V4 * (up * up))
    c1 = ka3 * ((al * al) * ((al * al) * ((up * up) * (up * up * up * up))))
    x13 = ka3 * (n1 * n3)
    y23 = q * n3
    V24 = (V6 * V6) * (V6 * V6)
    P1 = ka3 * (V24 * V6) + p * n1
    P2 = (ka3 * ka3) * (V24 * V6) - p * q
    P3 = ka3 * V24 - n1 * q
    R03 = R23 + l * w0
    T = p * r02
    B = K * (n1 * r12)
    kc = ka * ((al * al * al * al) * ((up * up) * (up * up * up * up)))
    return [q - ((p + c1 * n1) + l * n3),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P3 * P3) - 1,
            R23 * R23 * R23 * ((1 - V6 * y23) * (1 - V6 * y23)) - 1,
            R23 * R23 * R23 * ((x13 + y23) * (2 + V6 * (x13 - y23))) + (3 * (R23 * R23 * w1) + V6 * (3 * (R23 * (w1 * w1)) + V6 * (w1 * w1 * w1))) * ((1 + V6 * x13) * (1 + V6 * x13)),
            R03 * R03 * R03 * ((1 + p * n3) * (1 + p * n3)) - 1,
            ((p * w0 + K * (n1 * w1)) - 2 * (n3 * R23)) - l * (T + B),
            ((n3 * w1 - q * r12) + V4 * (p * s01)) - (ka2 * V4) * (T + B),
            ((n3 * w0 - B) + kc * (n1 * s01)) - (T + q * r02)]
