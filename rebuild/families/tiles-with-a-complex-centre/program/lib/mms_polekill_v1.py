import mms_prog_v1 as PG

def polek(Bd, g):
    p = PG.P5(Bd)
    m, add, sub, sq = (Bd.mul, Bd.add, Bd.sub, lambda x: Bd.mul(x, x))
    f0, f1, f2, f3, f4 = p.f
    a, M, S, N, L, m3a, a2 = (p.a, p.M, p.S, p.N, p.L, p.m3a, sq(p.a))
    s3, s9 = (p.s3(), p.s9())
    if g == 1:
        y, h3c, h4c, Hc = (f1, p.cube(f3), p.cube(f4), p.cube(f2))
        x = m(s3, f0)
        x3 = m(s9, p.cube(f0))
        g1 = sub(p.one, x3)
        T2, T3 = (p.T2(x), p.T3(x, y))
        c4 = m(m(s3, h4c), m(m(a2, y), T3))
        M5 = add(m(p.cube(y), sub(m(N, h3c), m(m(m(a, L), x3), h4c))), m(m(M, m(p.s6(), S)), m(p.cube(f0), Hc)))
        Lam = sub(c4, m(m(m(p.m1, a), M), m(Hc, T2)))
        nu = add(sub(c4, m(m(sq(M), Hc), T2)), m(m(h3c, m(p.m2, M)), m(s3, T2)))
        V = m(m(g1, a), m(h3c, Lam))
        return [sub(m(M5, nu), V), V, x]
    xi, w, C, q, k = p.f
    w2, e2 = (sq(w), m(p.s6(), sq(xi)))
    x3 = m(s9, p.cube(xi))
    Cc, qc, kc = (p.cube(C), p.cube(q), p.cube(k))
    A1 = sub(m(sq(m3a), e2), m(sq(M), w2))
    A2 = sub(p.one, m(a2, e2))
    M5 = sub(sub(m(m(a, L), kc), m(m(m(p.s6(), S), p.cube(xi)), m(M, Cc))), m(x3, m(N, qc)))
    g1 = sub(p.one, x3)
    cA = m(m(Cc, w2), A2)
    qA = m(m(s3, qc), A1)
    Lh = sub(Bd.neg(m(m(p.m2, M), cA)), qA)
    nu = sub(m(m(kc, a), m(m(M, p.m1), m(s3, A2))), m(w, add(qA, m(sq(M), cA))))
    V = m(m(g1, a), m(kc, Lh))
    return [sub(m(m(w2, M5), nu), V), V, m(s3, xi)]
