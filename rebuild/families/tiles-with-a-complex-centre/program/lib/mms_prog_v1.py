NU = 5
GR = ['I', 'II', 'III', 'IV', 'V']

class P5:

    def __init__(self, Bd):
        self.B = Bd
        self.f = [Bd.fv(j) for j in range(NU)]
        self.m1, self.m2, self.m3, self.s = (Bd.pv(k) for k in range(4))
        m, add, one = (Bd.mul, Bd.add, Bd.one())
        self.one = one
        self.S = m(self.s, self.s)
        self.a = add(one, self.S)
        self.M = add(m(self.m1, self.a), self.m2)
        self.N = add(one, m(add(self.m1, self.m3), self.S))
        self.L = add(one, m(self.m1, self.S))
        self.m3a = m(self.m3, self.a)

    def cube(self, x):
        return self.B.mul(self.B.mul(x, x), x)

    def s3(self):
        return self.B.mul(self.S, self.s)

    def s6(self):
        t = self.s3()
        return self.B.mul(t, t)

    def s9(self):
        return self.B.mul(self.s6(), self.s3())

    def T1(self, y):
        B, My = (self.B, self.B.mul(self.M, y))
        return B.mul(B.sub(self.m3a, My), B.add(self.m3a, My))

    def T2(self, x):
        B = self.B
        return B.mul(B.sub(self.a, x), B.add(self.a, x))

    def T3(self, x, y):
        B, My, mx = (self.B, self.B.mul(self.M, y), self.B.mul(self.m3, x))
        return B.mul(B.sub(My, mx), B.add(My, mx))

def rows5(Bd, g):
    p = P5(Bd)
    m, add, sub, sq = (Bd.mul, Bd.add, Bd.sub, lambda x: Bd.mul(x, x))
    f0, f1, f2, f3, f4 = p.f
    a, M, S, N, L, m3a = (p.a, p.M, p.S, p.N, p.L, p.m3a)
    if g != 2:
        x = f0 if g != 1 else m(p.s3(), f0)
        y = f1
        y2 = sq(y)
        x2 = sq(f0) if g != 1 else m(p.s6(), sq(f0))
        x3 = m(sq(f0), f0) if g != 1 else m(p.s9(), m(sq(f0), f0))
        CU = sub(add(m(p.m1, a), m(p.m2, x3)), m(M, m(y2, y)))
        D13 = add(m(M, y2), m3a)
        D23 = add(m(M, y2), m(p.m3, x2))
        a2xy = m(sq(a), m(f0, y))
    if g == 0:
        W2 = sq(f2)
        R1 = sub(sub(x2, a), m(m(a, S), W2))
        R2 = sub(m(m(sq(f3), N), D13), m(m3a, M))
        R3 = sub(m(m(sq(f4), L), D23), m(p.m3, M))
        rest = add(m(m(p.cube(f3), y), p.T1(y)), m(m(p.cube(f4), a2xy), p.T3(x, y)))
        K = sub(m(m(m(sq(M), a), x), sub(p.one, W2)), m(m(sq(S), m(W2, f2)), rest))
    elif g == 1:
        R1 = sub(m(sq(f2), sub(x2, a)), a)
        R2 = sub(m(m(sq(f3), N), D13), m(m3a, M))
        R3 = sub(m(m(sq(f4), L), D23), m(p.m3, M))
        K = add(sub(m(m(p.cube(f3), y), p.T1(y)), m(m(p.cube(f2), m(sq(M), f0)), p.T2(x))), m(p.s3(), m(m(p.cube(f4), a2xy), p.T3(x, y))))
    elif g == 2:
        xi, w, C, q, k = p.f
        w2, e2, e3 = (sq(w), m(p.s6(), sq(xi)), m(p.s9(), p.cube(xi)))
        CU = sub(add(m(m(p.m1, a), e3), p.m2), m(M, m(w2, w)))
        R1 = sub(m(sq(C), sub(p.one, m(a, e2))), a)
        R2 = sub(m(m(sq(q), N), add(m(M, w2), m(m3a, e2))), m(m(m3a, M), w2))
        R3 = sub(m(m(sq(k), L), add(m(M, w2), p.m3)), m(m(p.m3, M), w2))
        A1 = sub(m(sq(m3a), e2), m(sq(M), w2))
        A2 = sub(p.one, m(sq(a), e2))
        A3 = sub(m(sq(M), w2), sq(p.m3))
        K = add(m(xi, add(m(m(p.s3(), p.cube(q)), A1), m(m(p.cube(C), m(sq(M), w2)), A2))), m(m(p.cube(k), sq(a)), A3))
    elif g == 3:
        R1 = sub(m(sq(f2), sub(x2, a)), a)
        R2 = sub(m(m(sq(f3), N), D13), m(m3a, M))
        R3 = sub(m(m(sq(f4), L), D23), m(S, m(p.m3, M)))
        K = add(sub(m(p.s3(), m(m(p.cube(f3), y), p.T1(y))), m(m(p.cube(f2), m(sq(M), x)), p.T2(x))), m(m(p.cube(f4), a2xy), p.T3(x, y)))
    else:
        R1 = sub(m(sq(f2), sub(x2, a)), a)
        R2 = sub(m(m(sq(f3), N), D13), m(S, m(m3a, M)))
        R3 = sub(m(m(sq(f4), L), D23), m(p.m3, M))
        K = add(sub(m(m(p.cube(f3), y), p.T1(y)), m(m(p.cube(f2), m(sq(M), x)), p.T2(x))), m(p.s3(), m(m(p.cube(f4), a2xy), p.T3(x, y))))
    return [CU, R1, R2, R3, K]

def kills5(Bd, g):
    p = P5(Bd)
    m, add, sub, sq = (Bd.mul, Bd.add, Bd.sub, lambda x: Bd.mul(x, x))
    f0, f1, f2, f3, f4 = p.f
    a, M, S, N, L, m3a = (p.a, p.M, p.S, p.N, p.L, p.m3a)
    y = f1
    if g == 0:
        x = f0
        x3, y3 = (p.cube(x), p.cube(y))
        S2W3 = m(sq(S), p.cube(f2))
        aL4, N3 = (m(m(a, L), p.cube(f4)), m(N, p.cube(f3)))
        g1 = sub(p.one, x3)
        Mh = sub(m(M, x3), m(m(S2W3, y3), sub(m(aL4, x3), N3)))
        W1 = sub(M, m(S2W3, sub(aL4, N3)))
        Dl = m(m(a, S2W3), g1)
        Ec = add(m(m(m(p.m1, p.m2), x), sq(f2)), m(m(m(S, p.cube(f2)), y), m(p.m3, add(m(p.m1, f3), m(m(p.m2, x), f4)))))
        n1 = add(add(p.m1, m(p.m2, x)), m(p.m3, y))
        Qh = sub(m(m(m(a, S), g1), Ec), m(Mh, n1))
        J = m(add(p.one, m(a, sq(f2))), add(add(p.one, x), sq(x)))
        return [Mh, W1, Dl, Qh, J]
    if g == 1:
        s3 = p.s3()
        X3 = p.cube(f0)
        x = m(s3, f0)
        s8, s9 = (m(p.s6(), S), p.s9())
        aL4, N3 = (m(m(a, L), p.cube(f4)), m(N, p.cube(f3)))
        M5 = add(m(p.cube(y), sub(N3, m(m(s9, X3), aL4))), m(m(M, s8), m(X3, p.cube(f2))))
        g1 = sub(p.one, m(s9, X3))
        num = sub(m(M, add(p.m1, m(m(p.m2, a), x))), m(m(p.m3, m3a), y))
        Lh = sub(m(m(m(p.m2, M), m(f0, p.cube(f2))), p.T2(x)), m(m(y, p.cube(f3)), p.T1(y)))
        V = m(g1, Lh)
        return [sub(m(M5, num), V), V, x]
    if g == 2:
        xi, w, C, q, k = p.f
        s3, s8, s9 = (p.s3(), m(p.s6(), S), p.s9())
        w2, e2, X3 = (sq(w), m(p.s6(), sq(xi)), p.cube(xi))
        aLk3 = m(m(a, L), p.cube(k))
        M5 = sub(sub(aLk3, m(m(s8, X3), m(M, p.cube(C)))), m(m(s9, X3), m(N, p.cube(q))))
        g1 = sub(p.one, m(s9, X3))
        Z = m(s3, xi)
        num = add(m(Z, m(M, p.m1)), m(a, sub(m(p.m2, M), m(sq(p.m3), w))))
        A1 = sub(m(sq(m3a), e2), m(sq(M), w2))
        A2 = sub(p.one, m(sq(a), e2))
        Lh = sub(p.B.neg(m(m(m(p.m2, M), p.cube(C)), m(w2, A2))), m(m(s3, p.cube(q)), A1))
        V = m(m(g1, xi), Lh)
        return [sub(m(m(w2, M5), num), V), V, Z]
    x = f0
    num = sub(m(M, add(p.m1, m(m(p.m2, a), x))), m(m(p.m3, m3a), y))
    A = m(m(m(p.m2, M), m(x, p.cube(f2))), p.T2(x))
    Bq = m(m(y, p.cube(f3)), p.T1(y))
    if g == 3:
        Bq = m(p.s3(), Bq)
    return [m(m(num, a), p.s3()), sub(A, Bq)]
