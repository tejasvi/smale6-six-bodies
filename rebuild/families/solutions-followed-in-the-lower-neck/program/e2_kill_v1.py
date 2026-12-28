#!/usr/bin/env python3
"""e2_kill_v1"""
import ln_ptm_v2 as LN
from w0h_kill_v1 import prune


def forms(V):
    e, s, m1, m2, m3, U2, U3, x, y, a, b, h, T, kT = (V[k] for k in ('e', 's', 'm1', 'm2', 'm3', 'U2', 'U3', 'x', 'y', 'a', 'b', 'h', 'T', 'kT'))
    e2, s2 = e * e, s * s
    A, B = U2 * U2, U3 * U3
    pa, pb = e2 * B, e2 * A
    a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
    X, Y = U3 * y, U2 * x
    X3 = (X * X) * X
    C12, C13, C23 = X * b, Y * a, (X * Y) * h
    x2, y2 = x * x, y * y
    N2 = (b3 * (U3 * (y * y2))) * ((pa - 1) * (m1 * pa + m3)) + (m2 * (U2 * (x * x2))) * (a3 * (pb - 1) + (e2 * (B - A)) * (X3 * h3))
    t3 = A * U2
    e4 = e2 * e2
    gw = s2 * s
    x3w = ((e2 * e4) * t3) * X3
    Dw = 1 - x3w
    tN = t3 * N2
    C233 = (C23 * C23) * C23
    PP = m2 * m3
    wl, wc = Dw * T, Dw * C23
    A0 = wl * (gw * (1 - m1))
    kN = kT * tN
    wE = Dw * (gw * (m3 * C12 + m2 * C13)) - N2 * (t3 * (m3 * X + m2 * Y) + (e2 * gw) * A)
    wH = PP * wc + e4 * wE
    wO = ((gw * (pa - 1)) * Dw) * (C233 - X3 * b3) - tN * X3
    P3 = 3 * PP
    P32 = P3 * PP
    T2 = T * T
    T3 = T2 * T
    ew = e4 * wE
    tE = ((wE * (P32 * (wc * wc) + (P3 * ew) * wc + ew * ew)) * Dw) * T3
    H3T = ((wH * wH) * wH) * T2
    CD = C233 * Dw
    F = {}
    for t, wm in (('p', -kN), ('m', kN)):
        wA = A0 + wm
        ma = e4 * wA
        wF = PP * wl + ma
        wX = (((wA * (P32 * (wl * wl) + (P3 * ma) * wl + ma * ma)) * CD - tE) + wO * ((wF * wF) * wF)) - wm * H3T
        F.update({'wA' + t: wA, 'wF' + t: wF, 'wX' + t: wX, 'nX' + t: -wX})
    D3 = (Dw * Dw) * Dw
    wY = ((Dw * C233 + e4 * wO) * D3) * T3
    F.update(dict(e2=e2, s2=s2, A=A, B=B, pa=pa, pb=pb, a3=a3, b3=b3, h3=h3, X=X, Y=Y, X3=X3, C12=C12, C13=C13, C23=C23, x2=x2, y2=y2, N2=N2, t3=t3, e4=e4, gw=gw, x3w=x3w, Dw=Dw, tN=tN, C233=C233, PP=PP, wl=wl, wc=wc,
                  A0=A0, kN=kN, wE=wE, wH=wH, wO=wO, tE=tE, H3T=H3T, CD=CD, D3=D3, T3=T3, wY=wY, ntN=-tN))
    return F


NAMES = ('e2', 's2', 'A', 'B', 'pa', 'pb', 'a3', 'b3', 'h3', 'X', 'Y', 'X3', 'C12', 'C13', 'C23', 'x2', 'y2', 'N2', 't3', 'e4', 'gw', 'x3w', 'Dw', 'tN', 'C233', 'PP', 'wl', 'wc', 'A0', 'kN', 'wE', 'wH', 'wO', 'tE', 'H3T', 'CD', 'D3',
         'T3', 'wY', 'ntN', 'wAp', 'wFp', 'wXp', 'nXp', 'wAm', 'wFm', 'wXm', 'nXm')
OUT = ('nXp', 'nXm', 'wY', 'tN', 'ntN', 'Dw', 'C23', 'T')


def kill_prog_full():
    P = LN.Prog()
    Bq = LN.base_trace(P)
    U2, V3 = LN.pv(P, 3), LN.pv(P, 4)
    x, y, a, b, h = (LN.fv(P, j) for j in range(5))
    U3 = Bq['iu'] * U2 + Bq['G'] * V3
    F = forms(dict(e=Bq['e'], s=Bq['s'], m1=Bq['m1'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, x=x, y=y, a=a, b=b, h=h, T=Bq['T'], kT=Bq['kTn']))
    F['T'] = Bq['T']
    KOt = [F[k] for k in OUT]
    CHK = {nm: Bq[nm].i for nm in ('S', 'C', 'Pv', 'Qv', 'G', 'm1', 'dl', 'm2', 'm3', 't', 'tau3', 'T', 'kTn') if nm in Bq}
    CHK['U3'] = U3.i
    for nm in NAMES:
        CHK[nm] = F[nm].i
    nodes, remap = prune(P.nodes, [q.i for q in KOt])
    return nodes, [remap[q.i] for q in KOt], {nm: remap[i] for nm, i in CHK.items() if i in remap}, [], dict(pin='LN', chart='W2')


if __name__ == '__main__':
    from collections import Counter
    LN.set_sc(96)
    n, KO, CHK, DENS, _ = kill_prog_full()
    print(len(n), Counter(q[0] for q in n), KO, 'checkpoints', len(CHK), 'rcp', [q for q in n if q[0] == 'rcp'])
