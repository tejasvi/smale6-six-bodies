"""the rows of the chart ChartSP1R0H1323Mix3V1: six equations in six unknowns X with the parameters p = (u, C, t)"""
NX = 6
NP = 3
PARAMS = ('u', 'C', 't')
XNAMES = ('X0', 'X1', 'X2', 'X3', 'X4', 'X5')
A, W, N, K = 1, 3, 23, 2


def rows(X, p):
    u, C, t = p
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    one = 1
    a1, a2 = (one, X[0]) if A == 1 else (X[0], one)
    ua = u * a2
    Pq = [pl * a1 + mi * ua, mi * a1 + pl * ua, mi * (a1 + ua)][K]
    w = {1: (one, X[1], X[2]), 2: (X[1], one, X[2]), 3: (X[1], X[2], one)}[W]
    P2 = Pq * Pq
    Cq = C * q
    Cq2 = Cq * Cq
    a12, a22 = a1 * a1, a2 * a2
    W2 = [x * x for x in w]
    B = {12: (a22 - a12) * (W2[1] - W2[0]), 13: (P2 - Cq2 * a12) * (W2[2] - W2[0]), 23: (P2 - Cq2 * a22) * (W2[2] - W2[1])}
    nl = (a12 * W2[0], a22 * W2[1], P2 * W2[2])
    ix = {12: (0, 1), 13: (0, 2), 23: (1, 2)}
    K12 = Cq2 * W2[2] * (a12 * W2[1] - a22 * W2[0])
    K13 = W2[1] * (Cq2 * a12 * W2[2] - P2 * W2[0])
    K23 = W2[0] * (P2 * W2[1] - Cq2 * a22 * W2[2])
    r0 = P2 * (a22 + u * a12) + C * Cq2 * a12 * a22
    r1 = Pq * (w[2] * W2[2]) - q * (a1 * (w[0] * W2[0]) + ua * (w[1] * W2[1]))
    out = [r0, r1, X[3] * X[3] * B[N] - nl[ix[N][0]] * nl[ix[N][1]]]
    oth = [m for m in (12, 13, 23) if m != N]
    for i, m in enumerate(oth):
        com = (set(ix[N]) & set(ix[m])).pop()
        fn = [x for x in ix[N] if x != com][0]
        fm = [x for x in ix[m] if x != com][0]
        out.append(X[4 + i] * X[4 + i] * B[m] * nl[fn] - nl[fm] * B[N])
    D3 = {N: one, oth[0]: X[4] * X[4] * X[4], oth[1]: X[5] * X[5] * X[5]}
    out.append(K12 * D3[12] - K13 * D3[13] - K23 * D3[23])
    return out
