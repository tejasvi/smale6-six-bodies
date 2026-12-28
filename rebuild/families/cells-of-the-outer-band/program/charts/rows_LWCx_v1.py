"""rows_LWCx_v1.py): rows_LWC_v1.py (lawW/deliv_4767_seam_v3/rows) with the eliminated unknown put back, as did
for LWB0 (rows_LWB0x_v1.py): tenth unknown p, row 0 = p - (Q + g^4 be^12 mu - kc^8 g^10 be^18 N) (the momentum), and P := p in the nine rows of .
Parameters (be, g, kc): 1/m1 = g^2 be^6, 1/m2 = g^6 be^6, m2/m3 = kc^4 g^20 be^36, m0 = 1.  Unknowns (Q, mu, N, W0, R23, r2, r1, r12, W1, p)."""
NX = 10
NP = 3
PARAMS = ('be', 'g', 'kc')


def rows(x, P_):
    be, g, kc = P_
    Q, mu, N, W0, R23, r2, r1, r12, W1, p = x
    b2 = be * be
    b4 = b2 * b2
    b6 = b4 * b2
    b12 = b6 * b6
    b18 = b12 * b6
    b42 = (b18 * b18) * b6
    g2 = g * g
    G = g2 * g2
    g6 = G * g2
    g10 = g6 * G
    g12 = g6 * g6
    g24 = g12 * g12
    g30 = g24 * g6
    k2 = kc * kc
    k4 = k2 * k2
    k8 = k4 * k4
    k12 = k8 * k4
    a4 = G * b12
    h = g6 * b6
    e1 = k8 * (g10 * b18)
    d1 = (k12 * g30) * b42
    P = p
    X2 = P * Q - d1 * b12
    X1 = P * mu - d1
    X12 = mu * Q + (k12 * g24) * (b18 * b18)
    y23 = 1 - h * (Q * N)
    y13 = 1 - (h * b12) * (mu * N)
    bm = b12 * mu
    R03 = R23 + (g10 * b18) * W0
    return [p - ((Q + a4 * mu) - e1 * N),
            r2 * r2 * r2 * (X2 * X2) - 1,
            r1 * r1 * r1 * (X1 * X1) - 1,
            r12 * r12 * r12 * (X12 * X12) - 1,
            R23 * R23 * R23 * (y23 * y23) - 1,
            W1 * (3 * (R23 * R23) + h * (W1 * (3 * R23 + h * W1))) * (y13 * y13) + (R23 * R23 * R23) * ((N * (Q - bm)) * (2 - h * (N * (bm + Q)))),
            R03 * R03 * R03 * ((1 + P * N) * (1 + P * N)) - 1,
            P * W0 - mu * W1 - (2 * k8) * (N * R23) - e1 * (P * r2 - mu * r12),
            N * W1 - (Q - a4 * mu) * r12 + P * ((G * b4) * r1 - a4 * r2),
            N * W0 - (G * b4) * (mu * r1) + mu * r12 - (P + Q) * r2]
