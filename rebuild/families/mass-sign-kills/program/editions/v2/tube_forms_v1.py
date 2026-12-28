"""The numerator and the denominator of the mass ratio m5/m1 in the unknowns of a chart, in four forms."""
LAST = {}

def forms(X_, p, K, f):
    u, C, t = p
    a2, e, h, d12, d13, d23 = X_
    it = t * 1j
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    ua = u * a2
    P = [pl + mi * ua, mi + pl * ua, mi * (1 + ua)][K]
    P2, Cq = P * P, C * q
    LAST.update(P=P, Cq=Cq)
    g, a22 = Cq * Cq, a2 * a2
    D0 = g * a22 * (1 - h * h * h)
    if f == 0:
        c = lambda z: z * z * z
        return c(d12) * (g * (1 - a22)) - c(d23) * (P2 - g * a22) + c(d13) * (P2 - g), D0
    e2, gh = e * e, g * h
    G2, P4 = gh * gh, P2 * P2
    A, B = G2 * (e2 - a22 * a22), e2 * (G2 - P4)
    W = g * (1 - a22) * B + (P2 - g) * A
    a, b = {1: (d12, d23), 2: (d13, d23), 3: (d13, d12)}[f]
    df = (a - b) * (a * a + a * b + b * b)
    return df * W, {1: B, 2: A, 3: A - B}[f] * D0

_Q = {}

def prog(G, K, f):

    if (K, f) not in _Q:
        P = G.Prog()
        v = [G.Reg(P, P.var(a)) for a in range(19)]
        N, D = forms(v[13:], v[:3], K, f)
        o = []
        for side in (0, 1):
            gr, gi, h, r1, r2 = v[3 + 5 * side:8 + 5 * side]
            g_ = gr + gi * 1j
            hg = (h * h) * g_
            o += [r1 * 1j - g_ * D, (r2 * 1j + hg * N) if side == 0 else (r2 * 1j - hg * N)]
        _Q[K, f] = P.ins, [z.i for z in o], LAST['P'].i, LAST['Cq'].i
    return _Q[K, f][:2]
