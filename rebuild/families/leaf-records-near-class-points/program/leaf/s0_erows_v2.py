import sys
import json
from fractions import Fraction as Fr
import s0_erows_v1 as V1
from s0_erows_v1 import Du, DA, SAlg, BAlg, w_dual

def base_X(D, G, eps, Dl, Ap, pE, m1v1):
    m1 = Du(None, m1v1)
    A = Du(Ap, None)
    I = D.c(0, 1)
    Tau = D.mul(D.c(0, -1), Du(G.sub(pE, G.mul(G.cst(Fr(3), Fr(0)), Ap)), Dl))
    one, half = (D.c(1), D.c(Fr(1, 2)))
    h = D.mul(m1, A)
    T = D.sub(one, D.mul(m1, Tau))
    om = D.sub(one, m1)
    m2 = D.mul(D.mul(om, D.add(one, h)), half)
    m3 = D.mul(D.mul(om, D.sub(one, h)), half)
    return dict(m1=m1, A=A, Tau=Tau, m2=m2, m3=m3, Tp=D.add(T, I), Tm=D.sub(T, I))

def root_rows_X(G, eps, Dl, Ap, z, WT, m1v1):
    pE, uE, h1, h3, K, rE, v2, v3 = z
    e2 = G.mul(eps, eps)
    D = DA(G, e2)
    bb = base_X(D, G, eps, Dl, Ap, pE, m1v1)
    m1, m2, m3, Tp, Tm = (bb['m1'], bb['m2'], bb['m3'], bb['Tp'], bb['Tm'])
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    W = w_dual(D, WT, m1, bb['A'], bb['Tau'])
    Tp2 = D.sq(Tp)
    m2s = D.sq(m2)
    c0 = D.mul(D.mul(m1, m2), Tp2)
    c1 = D.mul(D.c(2), D.mul(m2s, Tp2))
    c2 = D.add(D.mul(D.sq(m1), Tp2), W)
    c3 = D.mul(D.c(2), c0)
    c4 = D.mul(m2s, Tp2)
    u22 = D.sq(u2)
    RQ = D.add(D.add(D.add(D.add(c0, D.mul(c1, u2)), D.mul(c2, u22)), D.mul(c3, D.mul(u22, u2))), D.mul(c4, D.sq(u22)))
    RA = D.add(D.add(D.mul(m1, Tp), D.mul(D.mul(m2, Tp), u2)), D.mul(D.mul(m3, Tm), u3))
    one, two = (G.cst(Fr(1), Fr(0)), G.cst(Fr(2), Fr(0)))
    aE = G.mul(uE, uE)
    E1 = G.add(G.add(G.mul(G.mul(uE, uE), uE), G.mul(pE, uE)), two)
    E3 = G.sub(G.mul(G.mul(h1, h1), G.sub(one, aE)), one)
    E4 = G.sub(G.mul(G.mul(h3, h3), G.add(one, aE)), one)
    rE2 = G.mul(rE, rE)
    E5 = G.sub(G.mul(G.mul(two, G.mul(K, K)), G.add(one, rE2)), one)
    E6 = G.sub(G.sub(G.mul(G.mul(h1, h1), h1), G.mul(rE, G.mul(G.mul(h3, h3), h3))), G.mul(G.mul(G.mul(G.mul(K, K), K), rE), G.sub(rE2, one)))
    Rr = G.add(G.add(rE2, rE), one)
    rows = [E1, E3, E4, E5, E6, Rr, RQ.v1, RA.v1]
    return (rows, dict(RQ=RQ, RA=RA, E=dict(E1=E1, E3=E3, E4=E4, E5=E5, E6=E6, Rr=Rr), D=D, u2=u2, u3=u3))

def class_rows_X(G, eps, Ap, zr, zc, sx, st, mu):
    pE, uE, h1, h3, KE, rE, v2, v3 = zr
    w, t, e12, e13, kap = zc
    e2 = G.mul(eps, eps)
    D = DA(G, e2)
    one = D.c(1)
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    a, b = (D.sq(u2), D.sq(u3))
    sw = w if sx is None else G.mul(sx, w)
    x2 = Du(None, G.mul(sw, sw))
    tt = t if st is None else G.mul(st, t)
    rho = Du(rE, tt)
    h12, h13, K = (Du(h1, e12), Du(h3, e13), Du(KE, kap))
    rho2 = D.sq(rho)
    F2 = D.sub(D.mul(D.mul(D.sq(h12), D.sub(a, one)), D.sub(x2, a)), a)
    F3 = D.sub(D.mul(D.mul(D.sq(h13), D.sub(b, one)), D.sub(D.mul(rho2, x2), b)), b)
    F4 = D.sub(D.mul(D.mul(D.sq(K), D.sub(b, a)), D.sub(D.mul(a, rho2), b)), D.mul(a, b))
    a2, b2 = (D.sq(a), D.sq(b))
    F5x = D.sub(D.sub(D.mul(D.pw(h12, 3), D.sub(a2, x2)), D.mul(D.mul(D.pw(h13, 3), rho), D.sub(b2, D.mul(rho2, x2)))), D.mul(D.mul(D.pw(K, 3), rho), D.sub(D.mul(a2, rho2), b2)))
    af, bf = (D.full(a), D.full(b))
    e3 = G.mul(e2, eps)
    e5 = G.mul(e2, e3)
    m1 = e5 if mu is None else G.mul(e5, mu)
    c1, c3 = (G.cst(Fr(1), Fr(0)), G.cst(Fr(3), Fr(0)))
    m3 = G.mul(G.mul(G.sub(c1, m1), G.sub(c1, G.mul(m1, Ap))), G.cst(Fr(1, 2), Fr(0)))
    w3 = G.mul(G.mul(w, w), w)
    sw3 = G.mul(G.mul(sw, sw), sw)
    tsq = G.mul(t, t)
    e2st = e2 if st is None else G.mul(e2, st)
    e4st2 = G.mul(e2st, e2st)
    inner = G.add(G.add(G.mul(c3, G.mul(G.mul(rE, rE), t)), G.mul(c3, G.mul(G.mul(rE, e2st), tsq))), G.mul(e4st2, G.mul(tsq, t)))
    GX = G.add(G.mul(G.mul(af, bf), G.sub(c1, G.mul(e3, sw3))), G.mul(G.mul(G.mul(m3, af), w3), inner))
    rows = [GX, F2.v1, F3.v1, F4.v1, F5x.v1]
    return (rows, dict(F2=F2, F3=F3, F4=F4, F5x=F5x, D=D, a=a, b=b, rho=rho, m3=m3, m1=m1))
CHARTS = ('B', 'A_reg', 'A_light')

def chart_params(G, chart, mvar, m3v):
    if chart == 'B':
        return (None, None, None)
    if chart == 'A_reg':
        return (None, m3v, m3v)
    if chart == 'A_light':
        return (mvar, None, m3v)
    raise ValueError(chart)
