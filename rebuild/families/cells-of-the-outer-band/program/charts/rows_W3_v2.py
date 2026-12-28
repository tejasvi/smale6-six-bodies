"""rows_W3_v2.py (v1 had a factor al^2 too many in c1: not used)): law W, regime V2, between m1^-10 and m2^(-10/3): A = 1/m1 = al^2, E = al k, m2/m3 = E^20, m2^(-1/3) = E^2 sg (PLAN_v1.md)."""
NX = 10
NP = 3
PARAMS = ('al', 'k', 'sg')


def rows(x, P):
    al, k, sg = P
    p, q, n1, n3, w0, w1, r12, r02, s01, R23 = x
    E = al * k
    E2 = E * E
    E4 = E2 * E2
    E6 = E4 * E2
    l = E6 * E4
    k2 = k * k
    c1 = E4 * k2
    s2 = sg * sg
    x13 = n1 * n3
    y23 = (s2 * sg) * (q * n3)
    E24 = (E6 * E6) * (E6 * E6)
    P1 = (s2 * sg) * (E24 * E6) + p * n1
    P2 = E24 * E6 - p * q
    P3 = E24 - n1 * q
    R03 = R23 + l * w0
    T = p * r02
    B = k2 * (n1 * r12)
    return [q - ((p + c1 * n1) + l * n3),
            s01 * s01 * s01 * (P1 * P1) - 1,
            r02 * r02 * r02 * (P2 * P2) - 1,
            r12 * r12 * r12 * (P3 * P3) - 1,
            R23 * R23 * R23 * ((1 - E6 * y23) * (1 - E6 * y23)) - 1,
            R23 * R23 * R23 * ((x13 + y23) * (2 + E6 * (x13 - y23))) + (3 * (R23 * R23 * w1) + E6 * (3 * (R23 * (w1 * w1)) + E6 * (w1 * w1 * w1))) * ((1 + E6 * x13) * (1 + E6 * x13)),
            R03 * R03 * R03 * ((1 + p * n3) * (1 + p * n3)) - 1,
            ((p * w0 + k2 * (n1 * w1)) - 2 * (n3 * R23)) - l * (T + B),
            ((n3 * w1 - q * r12) + (s2 * E4) * (p * s01)) - E4 * (T + B),
            ((n3 * w0 - B) + (c1 * s2) * (n1 * s01)) - (T + q * r02)]
