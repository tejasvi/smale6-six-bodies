#!/usr/bin/env python3
""


def base(env, chart, lift, A):
    r2, r3, s, a2, v4, v5, v6, v7, v8 = env
    m, a, sb = A.mul, A.add, A.sub
    t = m(m(s, s), s)
    it = m(A.iunit, t)
    w = a(a(A.one, it), m(m(sb(A.one, it), r2), a2))
    a3 = A.neg(m(w, A.inv(m(sb(A.one, it), r3))))
    e2, e3 = m(a2, a2), m(a3, a3)
    p3 = lambda z: m(m(z, z), z)  # noqa: E731
    d = dict(a2=a2, a3=a3, e2=e2, e3=e3, s=s, r2=r2, r3=r3)
    y2, y3, y4 = m(p3(v6), sb(e2, A.one)), m(p3(v7), sb(e3, A.one)), m(p3(v8), sb(e3, e2))
    if chart == 'huge':                       # v4 = h = 1 / d25, v5 = f = d35 / d25, v6 = d12, v7 = d13, v8 = h d23
        h3, f2 = p3(v4), m(v5, v5)
        f3, h2 = m(f2, v5), m(v4, v4)
        Nc = a(m(h3, sb(y2, y3)), y4)
        Dc = sb(A.one, f3)
        G = a(sb(m(f3, y2), y3), y4)
        H = a(m(f2, a(A.one, m(r2, h2))), m(r3, h2))
        d.update(F=f3)
    else:                                     # v4 = e = d25, v5 = d35, d12 = e r12, d13 = d35 r13, d23 = e d35 r23
        q2, q3 = m(v4, v4), m(v5, v5)
        C2, C3 = m(q2, v4), m(q3, v5)
        Nc = a(sb(m(C2, y2), m(C3, y3)), m(m(C2, C3), y4))
        Dc = sb(C2, C3)
        G = a(sb(y2, y3), y4)                 # g0; the true G is e^3 d35^3 g0
        H = a(a(m(q2, q3), m(r2, q3)), m(r3, q2))
        d.update(F=A.one, C23=m(C2, C3))
    if lift == 'B':
        Nc, G = A.neg(Nc), A.neg(G)
    mm = a(a(A.one, r2), r3)
    d.update(Nc=Nc, Dc=Dc, G=G, H=H, Sn=a(m(mm, Dc), Nc), sg=a(m(a(a(r2, r3), m(r2, r3)), Dc), m(mm, Nc)))
    return d


def kgparts(env, chart, lift, d, A):
    """pieces of kill S / GBEATF: KGn, mD, Yh, Bh, x2, x3, Gt (true G in the scaling of Nc, Dc), M1"""
    r2, r3, s, a2, v4, v5, v6, v7, v8 = env
    m, a, sb = A.mul, A.add, A.sub
    one = A.one
    p3 = lambda z: m(m(z, z), z)  # noqa: E731
    x2, x3 = A.inv(d['e2']), A.inv(d['e3'])
    if chart == 'huge':
        ih, i5 = A.inv(v4), A.inv(v5)
        h2 = m(v4, v4)
        y2, y3 = m(d['e2'], h2), m(d['e3'], m(h2, m(i5, i5)))
        d12, d13, d23 = v6, v7, m(v8, ih)
        e, d35 = ih, m(v5, ih)
        Gt = d['G']
        E3 = p3(ih)
        Nt = m(d['Nc'], E3)                   # true Nc, Dc
        Dt = m(d['Dc'], E3)
    else:
        i4, i5 = A.inv(v4), A.inv(v5)
        y2, y3 = m(d['e2'], m(i4, i4)), m(d['e3'], m(i5, i5))
        e, d35 = v4, v5
        d12, d13, d23 = m(e, v6), m(d35, v7), m(m(e, d35), v8)
        Gt = m(d['C23'], d['G'])
        E3 = p3(e)
        Nt, Dt = d['Nc'], d['Dc']
    if lift == 'B':
        d12, d13, d23 = A.neg(d12), A.neg(d13), A.neg(d23)
    c12, c13, c23 = p3(d12), p3(d13), p3(d23)
    iG = A.inv(Gt)
    M1, M5 = m(d['Dc'], iG), m(d['Nc'], iG)
    X2, X3 = m(r2, x2), m(r3, x3)
    k3 = lambda z: m(A.cst(3), z)  # noqa: E731
    P2, P3 = m(X2, y3), m(X3, y2)              # rho2 x2 y3, rho3 x3 y2
    S1 = a(m(m(r2, c12), sb(one, x2)), m(m(r3, c13), sb(one, x3)))
    fK = a(one, m(X2, Dt))
    cA, cC = m(c12, sb(d['e2'], one)), m(m(c23, sb(d['e3'], d['e2'])), a(one, X2))
    a03h, a04h = A.neg(k3(m(P2, E3))), A.neg(k3(m(P3, fK)))            # over M5
    A03d, A04d = A.neg(k3(m(P2, a(cA, cC)))), k3(m(P3, sb(S1, m(X2, Nt))))
    u2, u3 = sb(one, y2), sb(one, y3)
    vR = k3(m(u2, u3))
    vG = a(one, a(m(X2, y2), m(X3, y3)))
    vF = A.neg(k3(m(x2, u2)))
    A13, A14 = A.neg(k3(m(m(m(r2, c12), sb(one, x2)), u3))), A.neg(k3(m(m(m(r3, c13), sb(one, x3)), u2)))
    F3 = a(k3(x2), m(M1, m(X3, sb(c23, c12))))
    F4 = A.neg(m(m(r3, x2), sb(c23, c13)))
    p5 = lambda z: m(m(m(z, z), m(z, z)), z)  # noqa: E731
    yy = sb(y2, y3)
    Q = m(x2, sb(a(m(a(one, r2), m(p5(d12), m(u2, u2))), m(a(r2, r3), m(p5(d23), m(yy, yy)))), m(r2, m(p5(d13), m(u3, u3)))))
    F0 = k3(m(r3, a(Q, m(y2, a(cA, cC)))))
    w3, w4 = sb(m(vR, X3), m(M1, m(A14, vG))), sb(m(vR, X2), m(M1, m(A13, vG)))
    mD = sb(m(a04h, w4), m(a03h, w3))                                    # mDh / M5
    mDd = a(sb(m(A04d, w4), a(m(A03d, w3), k3(m(P2, m(A14, vG))))), k3(m(P3, m(A13, vG))))
    g3 = sb(m(vR, F4), m(A14, vF))
    g4 = sb(m(vR, F3), m(M1, m(A13, vF)))
    g4d = sb(m(vR, m(X3, sb(c23, c12))), m(A13, vF))
    mGd = sb(a(sb(k3(m(P2, g3)), m(A03d, m(M1, g3))), m(A04d, g4)), k3(m(P3, g4d)))
    q3 = sb(m(vG, m(M1, F4)), m(X3, vF))
    q4 = sb(m(vG, F3), m(X2, vF))
    mR = a(sb(m(vR, sb(m(X2, m(M1, F4)), m(X3, F3))), m(M1, m(A13, q3))), m(M1, m(A14, q4)))
    mA = sb(m(a04h, q4), m(a03h, q3))                                    # mAh / M5
    r23 = m(r2, r3)
    T1 = sb(m(r23, m(yy, mGd)), k3(m(r3, m(y2, mDd))))
    T2 = m(r23, m(m(y2, y3), m(Nt, mR)))
    T3 = m(M5, a(m(F0, mD), m(r23, m(m(u2, u3), m(sb(c13, c12), mA)))))
    KGn = sb(T1, a(T2, T3))
    Yh = a(m(m(r2, c12), sb(x2, y2)), m(m(r3, c13), sb(x3, y3)))
    Bh = a(a(Yh, one), a(m(r2, m(e, d['e2'])), m(r3, m(d35, d['e3']))))
    return dict(KGn=KGn, mD=mD, Yh=Yh, Bh=Bh, x2=x2, x3=x3, X2=X2, Gt=Gt, M1=M1, M5=M5, y2=y2, y3=y3, d12=d12, d13=d13, d23=d23, fK=fK, E3=E3, d35=d35, e=e)
