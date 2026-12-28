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

def hom_point(X_, A, Wn, Nn):

    one = 1
    a = (one, X_[0]) if A == 1 else (X_[0], one)
    w = {1: (one, X_[1], X_[2]), 2: (X_[1], one, X_[2]), 3: (X_[1], X_[2], one)}[Wn]
    d = {12: (one, X_[4], X_[5]), 13: (X_[4], one, X_[5]), 23: (X_[4], X_[5], one)}[Nn]
    return a, w, d

def forms_hom(X_, p, K, f, A, Wn, Nn):

    u, C, t = p
    (a1, a2), (w0, w1, w2), (d12, d13, d23) = hom_point(X_, A, Wn, Nn)
    x3 = X_[3]
    it = t * 1j
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    ua = u * a2
    P = [pl * a1 + mi * ua, mi * a1 + pl * ua, mi * (a1 + ua)][K]
    Cq = C * q
    LAST.update(P=P, Cq=Cq)
    P2, g = P * P, Cq * Cq
    one = lambda z: isinstance(z, int)
    m = lambda z, v: v if one(z) else z if one(v) else z * v
    sq = lambda z: 1 if one(z) else z * z
    cu = lambda z: 1 if one(z) else z * z * z
    a12, a22, w02, w12, w22 = sq(a1), sq(a2), sq(w0), sq(w1), sq(w2)
    r, z = m(Cq, m(a1, w0)), m(P, w2)
    D0 = m(r * r * r + z * z * z, a22)
    x33 = x3 * x3 * x3
    if f == 0:
        d3 = lambda a, b: (a - b) * (sq(a) + m(a, b) + sq(b))
        import os
        v_ = os.environ.get('ALT', '1')
        G_, H_ = g * (a12 - a22), (P2 - m(g, a12))
        if v_ == '3':
            G_, H_ = g * ((a1 - a2) * (a1 + a2)), (P - m(Cq, a1)) * (P + m(Cq, a1))
        S_ = G_ * d3(d12, d23) + H_ * d3(d13, d23)
        if v_ == '2':
            S_ = m(P2 - m(g, a22), d3(d13, d23)) + m(g * (a12 - a22), d3(d12, d13))
        return (Cq * x33) * S_, D0
    K12 = m(g, w22) * (m(a12, w12) - m(a22, w02))
    K13 = m(m(m(g, a12), w22) - m(P2, w02), w12)
    W = (g * (a12 - a22)) * K13 + (P2 - m(g, a12)) * K12
    a, b = {1: (d12, d23), 2: (d13, d23), 3: (d13, d12)}[f]
    df = (a - b) * (sq(a) + m(a, b) + sq(b))
    return (Cq * x33) * (df * W), {1: K13, 2: K12, 3: K12 - K13}[f] * D0

_Q = {}

def prog(G, K, f, hom=None):

    if (K, f, hom) not in _Q:
        P = G.Prog()
        v = [G.Reg(P, P.var(a)) for a in range(19)]
        N, D = forms(v[13:], v[:3], K, f) if hom is None else forms_hom(v[13:], v[:3], K, f, *hom)
        o = []
        for side in (0, 1):
            gr, gi, h, r1, r2 = v[3 + 5 * side:8 + 5 * side]
            g_ = gr + gi * 1j
            hg = (h * h) * g_
            o += [r1 * 1j - g_ * D, (r2 * 1j + hg * N) if side == 0 else (r2 * 1j - hg * N)]
        _Q[K, f, hom] = P.ins, [z.i for z in o], LAST['P'].i, LAST['Cq'].i
    return _Q[K, f, hom][:2]

class SV:

    pw = None

    def __init__(self, v, o=0, b=0):
        self.v, self.o, self.b = v, o, b

    @classmethod
    def sp(cls, n):
        if n not in cls.pw:
            h = n // 2
            cls.pw[n] = cls.sp(h) * cls.sp(n - h)
        return cls.pw[n]

    def up(self, o, b):
        v = self.v if self.o == o else (self.sp(self.o - o) if isinstance(self.v, int) and self.v == 1 else self.v * self.sp(self.o - o))
        return v if self.b == b else v * 2 ** (self.b - b)

    def add(self, x, sg):
        o, b = min(self.o, x.o), min(self.b, x.b)
        v, w = self.up(o, b), x.up(o, b)
        return SV(v + w if sg > 0 else v - w, o, b)

    def __add__(self, x):
        return self.add(x, 1)

    def __sub__(self, x):
        return self.add(x, -1)

    def __mul__(self, x):
        one = lambda z: isinstance(z, int) and z == 1
        return SV(x.v if one(self.v) else self.v if one(x.v) else self.v * x.v, self.o + x.o, self.b + x.b)

def forms_scaled(X_, p, K, f, EX, MU, MC, MT, E2):

    s, c3, x3 = p
    SV.pw = {1: s}
    one = SV(1)
    u, it = SV(1, MU), SV(x3 * 1j, MT)
    C = SV(c3) if MC == 0 else one + SV(c3, MC)
    pl, mi = one + it, one - it
    q = pl if K == 2 else mi
    a2, e, h, d12, d13, d23 = [SV(X_[j], EX[j], E2[j]) for j in range(6)]
    ua = u * a2
    P = pl + mi * ua if K == 0 else mi + pl * ua if K == 1 else mi * (one + ua)
    P2, Cq = P * P, C * q
    LAST.update(P=P, Cq=Cq)
    g, a22 = Cq * Cq, a2 * a2
    D0 = g * a22 * (one - h * h * h)
    if f == 0:
        c = lambda z: z * z * z
        N, D = c(d12) * (g * (one - a22)) - c(d23) * (P2 - g * a22) + c(d13) * (P2 - g), D0
    else:
        e2, gh = e * e, g * h
        G2, P4 = gh * gh, P2 * P2
        A, B = G2 * (e2 - a22 * a22), e2 * (G2 - P4)
        W = g * (one - a22) * B + (P2 - g) * A
        a, b = {1: (d12, d23), 2: (d13, d23), 3: (d13, d12)}[f]
        N, D = (a - b) * (a * a + a * b + b * b) * W, (B if f == 1 else A if f == 2 else A - B) * D0
    LAST.update(no=N.o, nb=N.b, do=D.o, db=D.b)
    return N.v, D.v
