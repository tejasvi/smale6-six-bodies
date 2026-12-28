"""rows_LWB0x_v1.py): rows_LWB0_v1.py (lawW/deliv_z1331_v1/rows, sha16 see SHA256SUMS there) with the eliminated unknown
put back: tenth unknown p (= d0 (e kb)^3 / sM), row 0 = p - (Q + al^4 mu - kb^8 al^10 N) (the momentum), and P := p in the nine rows of , so that
the chart has ten unknowns and ten rows as all of charts.  Parameters (al, up, kb): 1/m1 = al^2, m1^3/m2 = up^6, m2/m3 = (kb al^5)^4, m0 = 1.
Unknowns (Q, mu, N, W0, R23, r2, r1, r12, W1, p)."""
NX = 10
NP = 3
PARAMS = ('al', 'up', 'kb')


def rows(x, P_):
    al, up, kb = P_
    Q, mu, N, W0, R23, r2, r1, r12, W1, p = x
    a2 = al * al
    a4 = a2 * a2
    a6 = a4 * a2
    a10 = a6 * a4
    u2 = up * up
    u4 = u2 * u2
    v = u4 * u2
    k2 = kb * kb
    k4 = k2 * k2
    k8 = k4 * k4
    k12 = k8 * k4
    a24 = (a10 * a10) * a4
    d3 = (k12 * a24) * a6
    e1 = k8 * a10
    P = p
    X2 = P * Q - d3
    X1 = P * mu - v * d3
    X12 = mu * Q + k12 * a24
    y2 = v * Q
    y23 = 1 - a6 * (y2 * N)
    y13 = 1 - a6 * (mu * N)
    R03 = R23 + a10 * W0
    return [p - ((Q + a4 * mu) - e1 * N),
            r2 * r2 * r2 * (X2 * X2) - 1,
            r1 * r1 * r1 * (X1 * X1) - 1,
            r12 * r12 * r12 * (X12 * X12) - 1,
            R23 * R23 * R23 * (y23 * y23) - 1,
            W1 * (3 * (R23 * R23) + a6 * (W1 * (3 * R23 + a6 * W1))) * (y13 * y13) + (R23 * R23 * R23) * ((N * (y2 - mu)) * (2 - a6 * (N * (mu + y2)))),
            R03 * R03 * R03 * ((1 + P * N) * (1 + P * N)) - 1,
            P * W0 - mu * W1 - (2 * k8) * (N * R23) - e1 * (P * r2 - mu * r12),
            N * W1 - (Q - a4 * mu) * r12 + a4 * (P * (u4 * r1 - r2)),
            N * W0 - (a4 * u4) * (mu * r1) + mu * r12 - (P + Q) * r2]
