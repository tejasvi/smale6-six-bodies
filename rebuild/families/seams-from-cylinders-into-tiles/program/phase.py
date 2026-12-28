"""The second form of the test that the point is no solution: a sum of phases with balls."""
import balls as CK
import models as G
Ball = CK.Ball
b_add = CK.b_add
b_mul = CK.b_mul
b_scaleInt = CK.b_scaleInt
b_invOpt = CK.b_invOpt
q4ball = CK.q4ball


def b_conj(x):
    return Ball((x.c[0], -x.c[1]), x.r)


def capG2(u, p, q, qb, w, wb):
    return b_add(b_add(b_add(b_add(b_add(b_scaleInt(-3, wb), b_scaleInt(-3, w)), qb), q), b_scaleInt(6, p)), b_mul(u, b_add(b_add(b_add(b_add(b_add(b_add(b_add(b_scaleInt(-3, b_mul(wb, wb)), b_scaleInt(-9, b_mul(w, wb))), b_scaleInt(-3, b_mul(w, w))), b_mul(q, qb)), b_scaleInt(6, b_mul(p, qb))), b_scaleInt(6, b_mul(p, q))), b_scaleInt(15, b_mul(p, p))), b_mul(u, b_add(b_add(b_add(b_add(b_add(b_add(b_add(b_add(b_scaleInt(-1, b_mul(b_mul(wb, wb), wb)), b_scaleInt(-9, b_mul(b_mul(w, wb), wb))), b_scaleInt(-9, b_mul(b_mul(w, w), wb))), b_scaleInt(-1, b_mul(b_mul(w, w), w))), b_scaleInt(6, b_mul(b_mul(p, q), qb))), b_scaleInt(15, b_mul(b_mul(p, p), qb))), b_scaleInt(15, b_mul(b_mul(p, p), q))), b_scaleInt(20, b_mul(b_mul(p, p), p))), b_mul(u, b_add(b_add(b_add(b_add(b_add(b_add(b_add(b_scaleInt(-3, b_mul(b_mul(b_mul(w, wb), wb), wb)), b_scaleInt(-9, b_mul(b_mul(b_mul(w, w), wb), wb))), b_scaleInt(-3, b_mul(b_mul(b_mul(w, w), w), wb))), b_scaleInt(15, b_mul(b_mul(b_mul(p, p), q), qb))), b_scaleInt(20, b_mul(b_mul(b_mul(p, p), p), qb))), b_scaleInt(20, b_mul(b_mul(b_mul(p, p), p), q))), b_scaleInt(15, b_mul(b_mul(b_mul(p, p), p), p))), b_mul(u, b_add(b_add(b_add(b_add(b_add(b_add(b_scaleInt(-3, b_mul(b_mul(b_mul(b_mul(w, w), wb), wb), wb)), b_scaleInt(-3, b_mul(b_mul(b_mul(b_mul(w, w), w), wb), wb))), b_scaleInt(20, b_mul(b_mul(b_mul(b_mul(p, p), p), q), qb))), b_scaleInt(15, b_mul(b_mul(b_mul(b_mul(p, p), p), p), qb))), b_scaleInt(15, b_mul(b_mul(b_mul(b_mul(p, p), p), p), q))), b_scaleInt(6, b_mul(b_mul(b_mul(b_mul(p, p), p), p), p))), b_mul(u, b_add(b_add(b_add(b_add(b_add(b_scaleInt(-1, b_mul(b_mul(b_mul(b_mul(b_mul(w, w), w), wb), wb), wb)), b_scaleInt(15, b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), q), qb))), b_scaleInt(6, b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), qb))), b_scaleInt(6, b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), q))), b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), p)), b_mul(u, b_add(b_add(b_add(b_scaleInt(6, b_mul(b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), q), qb)), b_mul(b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), p), qb)), b_mul(b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), p), q)), b_mul(u, b_mul(b_mul(b_mul(b_mul(b_mul(b_mul(b_mul(p, p), p), p), p), p), q), qb)))))))))))))))


def cap2_kill_Q4(uq, x2, t):
    W2, lam, a1, b1, al, be, rho = uq
    one = G.c80_ofInt(1)
    x3 = G.q4_add(x2, t)
    W3 = G.q4_sub(W2, G.q4_mul(lam, t))
    c1 = G.q4_add(G.q4_neg(a1), G.q4_mul(t, al))
    d1 = G.q4_add(G.q4_neg(b1), G.q4_mul(t, be))
    A2 = G.q4_cb(a1)
    B2 = G.q4_cb(b1)
    A3 = G.q4_cb(c1)
    B3 = G.q4_cb(d1)
    R3 = G.q4_cb(rho)
    e3 = G.q4_mul(G.q4_cb(t), R3)
    lamP1 = G.q4_addC(lam, one)
    d10p = G.q4_mulI(G.q4_add(G.q4_mul(x2, lam), W2))
    d1p = G.q4_half(G.q4_add(lamP1, d10p))
    o2 = G.q4_mul(R3, G.q4_mul(G.q4_sub(W3, x3), G.q4_addC(B3, G.c80_ofInt(-1))))
    o3 = G.q4_mul(d1p, G.q4_subFromC(G.c80_ofInt(8), G.q4_mul(A2, e3)))
    o6 = G.q4_mul(R3, G.q4_mul(G.q4_sub(W2, x2), G.q4_subFromC(one, B2)))
    o7 = G.q4_mul(d1p, G.q4_subFromC(G.c80_ofInt(8), G.q4_mul(A3, e3)))
    nEh = G.q4_neg(G.q4_mul(R3, G.q4_mul(G.q4_addC(A2, G.c80_ofInt(-1)), G.q4_addC(B3, G.c80_ofInt(-1)))))
    dEta = G.q4_addC(G.q4_mul(G.q4_subFromC(one, G.q4_add(A2, B3)), e3), G.c80_ofInt(8))
    i3 = b_invOpt(q4ball(o3))
    i7 = b_invOpt(q4ball(o7))
    iE = b_invOpt(q4ball(dEta))
    iR = b_invOpt(q4ball(rho))
    if i3 is None or i7 is None or iE is None or (iR is None):
        return False
    tB = q4ball(t)
    uB = q4ball(G.q4_mul(t, t))
    m2 = b_mul(q4ball(o2), i3)
    m3 = b_mul(q4ball(o6), i7)
    etaH = b_mul(q4ball(nEh), iE)
    Q = b_scaleInt(2, b_mul(b_mul(m2, m3), iR))
    zu = b_add(b_add(b_mul(m2, q4ball(G.q4_add(a1, b1))), b_mul(m3, q4ball(G.q4_add(c1, d1)))), b_mul(tB, Q))
    zs = b_add(b_scaleInt(2, b_add(m2, m3)), b_mul(uB, b_mul(m2, m3)))
    zd = b_mul(tB, etaH)
    Gb = capG2(uB, zs, zd, b_conj(zd), zu, b_conj(zu))
    sB = b_add(Ball(one, 0), b_mul(uB, zs))
    ok = 0 < Gb.c[0] - Gb.r and 0 < sB.c[0] - sB.r
    return ok
