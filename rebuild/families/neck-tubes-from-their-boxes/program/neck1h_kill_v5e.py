#!/usr/bin/env python3
"""neck1h_kill_v5.py: kill programs, record seeds and kill atoms of the lower-neck PTM kinds.

outputs (KP and KO of v4 are exact prefixes: the new nodes are traced after every v4 node): DOM = 1 - y_PM^3 (KO 24;
y_PM = Z0 (O), e^2 U2^2 Z0 (Oa), dd Z0 = e s Z0 (S: DOM = 1 - dd^3 Z0^3)) and for O / Oa DOM2 = 1 - y_PM (1/y_PM^2)^2
(= 1 - y_PM^-3, KO 25; for large |y_PM|: He_lo O_40 has |y| ~ 16, DOM ratio 1.07).  Every T2 and K atom list of those
charts gets ge on the first passing DOM output (none = no kill reported).  Chart Oa also appends Z1^2, Z0^2 (KO 26, 27;
x_PM = a Z1, y_PM = a Z0, a = e^2 U2^2 = u3_PM^2) and its K atoms use ge on outputs 2, 3, 26, 27 instead of the PM
squares 4, 5 (products of three box-varying factors: ratio 2.2-2.5 on prod_W2 Oa_02; the factors pass).
T2 atom lists (all charts but HR) now also carry the two x / y nonzero atoms of the K lists (outputs 4, 5; Oa 26, 27):
the pieces' hTnz needs X.x, X.y != 0 at every record (T2 alone certified only u2^2, u3^2).  HR / OaNp / OaNm programs = v4.


v4 = v3 + charts OaNp / OaNm in RESOLVED form (K3 = G K3res; the plain K3 vanishes like G = e^3 s^3 at q = 0 inside the
boxes). OaN chart: a = e^2 U2^2 (= u3_PM^2), X' = x0 + G Xp, Y' = x0 + G Yp (x0 = +1 / -1), PM x = a Y', PM y = a X',
c12 = a C13, c13 = a C12, c23 = a C23, u2_PM = e U3, u2_PM^2 = -a + G e^2 W, W = 2 i U2 V3 + G V3^2:
  numh  = e + a x0 (-a Pv + m3v e^2 W) + a (m3v u2^2 Yp + m2v a Xp)                                   (num = G numh)
  L0res = m3v a C13^3 (-2 a e^2 W + G e^4 W^2 - a^2 (2 x0 Yp + G Yp^2)) / (u2^2 Y'^2)
          - m2v a^2 C12^3 (2 x0 Xp + G Xp^2) / X'^2                                                  (L0x = G L0res)
  K3res = kTn L0res - T numh, K3fres = -kTn L0res - T numh                                          (K3 = G K3res)
  seeds 1..5 = 1/u2^2, 1/u3^2, 1/A1, 1/Y'^2, 1/X'^2;  KO = [M5x, A1, u2^2, u3^2, Y'^2, X'^2, K3res R^0..KMAX,
  K3fres R^0..KMAX] (M5x and A1 uncleared on the PM values, as chart O).  v3 programs of O / S / Oa / HR unchanged.

v3 = v2 + chart S in SCALED form (dd = e s -> 0 at q = 0 inside the boxes; x_PM = dd Y, y_PM = dd X, c12_PM = dd C13,
c13_PM = dd C12, c23_PM = dd C23):  M5_S = M5x / dd^3, K3_S = K3 / dd, K3f_S = K3f / dd with
  B1n_S = C13^3 m1 u2^2 u3^2 (u2^2 - 1) + dd^3 C13^3 m2 u3^2 Y^3 (u2^2 - 1) + dd^3 C12^3 m3 u2^2 Y^3 (u3^2 - 1)
          + C23^3 m3 u2^2 (u2^2 - u3^2),   A1 = u3^2 (1 - dd^3 Y^3),   Mc_S = m2 C13^3 (u2^2 - 1)/u2^2 + m3 C12^3 (u3^2 - 1)/u3^2
  M5_S = -B1n_S / (u2^2 A1) - Mc_S,   L0_S = m2 C13^3 (u2^2/Y^2 - dd^2/u2^2) + m3 C12^3 (u3^2/X^2 - dd^2/u3^2),
  num_S = e^3 s^2 + m2 u2^2 Y + m3 u3^2 X   (m1 / dd = e^3 s^2),   seeds 1..5 = 1/u2^2, 1/u3^2, 1/A1, 1/Y^2, 1/X^2,
  KO = [M5_S, A1, u2^2, u3^2, Y^2, X^2, K3_S R^0..KMAX, K3f_S R^0..KMAX]  (R = 1/u3^2);
and seed size controls: env NECK1H_SEED_DEG (total degree of the inv_newton seeds; 0 = layout degree) and NECK1H_SEED_Q
(round seed coefficients to the 2^-q grid; 0 = no rounding): seeds cost bytes in every F record.

v2 replaces v1's fully cleared outputs (N5 conj D5, K3 * L0d: products of many varying factors, no kill on whole tubes:
He_lo O_16 lK = lKf = 0 in kt1a) by the UNCLEARED quantities with rcp nodes and record seeds,
normalized by powers of R = 1/A, A = u3_PM^2 = e^2 U2^2:
  charts O / S / Oa / OaNp / OaNm (PM values polynomial in the chart unknowns; swap of labels to PM as in v1):
    seeds 1..5 = 1/u2^2, 1/u3^2, 1/A1, 1/x^2, 1/y^2 (PM values), A1 = u3^2 (1 - x^3)
    KO = [M5x, A1, u2^2, u3^2, x^2, y^2, K3 R^0 .. K3 R^KMAX, K3f R^0 .. K3f R^KMAX]
    M5x = -(B1n / u2^2) / A1 - Mc,  Mc = m2 c12^3 (u2^2 - 1) / u2^2 + m3 c13^3 (u3^2 - 1) / u3^2   (= CHTail M5x, PM)
    K3 = kTn L0x - T num, K3f = -kTn L0x - T num, L0x = Mc - m2 c12^3 (1 - u2^2 / x^2) - m3 c13^3 (1 - u3^2 / y^2)
  chart HR:
    seeds 1..5 = 1/U2^2, 1/U3^2, 1/e^2, 1/X^2, 1/Yv^2 (Yv = X + G Yp)
    KO = [U2^2, U3^2, e^2, X^2, Yv^2, K3 R^0 .. K3 R^KMAX, K3f R^0 .. K3f R^KMAX],  R = (1/e^2)(1/U2^2)
    num = m1 + e^2 X (-Pv U2^2 + 2 i m3 U2 V3 + G m3 V3^2) + e^2 m3 U3^2 Yp
    L0  = -(m2 C12^3 / U2^2 + m3 C13^3 / U3^2) / e^2 + G^2 e^2 (m2 C12^3 U2^2 / X^2 + m3 C13^3 U3^2 / Yv^2)
Atoms (Lean: NECK1H.KPv through the AtomV2 lemmas):
  T2 (not HR): imNe (out M5x), ge (out A1), ge (out u2^2), ge (out u3^2)
  K: ge (out K3 R^k), ge (out K3f R^k) (one k for both, best relative margin), ge on the 4 squares of the L0x denominators
API: kill_prog_full(ch) -> (KP, KO, CHK, DENS, LAYOUT);  kill_prog(ch) -> (KP, KO);  seeds_for(ly, ch, rec, pins) -> seed
pairs (seed 0 = 1/3 first; replaces rec['seed']);  atoms_for(ly, ch, rec, pins) -> atoms or None (rec['seed'] = seeds_for);
kill_record(ly, ch, rec, pins) -> (seeds, atoms).  The caller sets LN.set_sc(96) first."""
import hashlib
import math
import os
import sys

sys.dont_write_bytecode = True
NL1 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(NL1, 'ptmlib'))
sys.path.insert(0, NL1)
import ln_ptm_v2 as LN  # noqa: E402
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402


CHARTS = ('O', 'S', 'Oa', 'HR', 'OaNp', 'OaNm')
KMAX = 8
KLOW = 4                                                      # v5e: highest power really computed for charts O, S, Oa
SEED_DEG = int(os.environ.get('NECK1H_SEED_DEG', '0'))
SEED_Q = int(os.environ.get('NECK1H_SEED_Q', '0'))


def sq(x):
    return x * x


def cube(x):
    return sq(x) * x


def rcp(P, x, k):
    return LN.T(P, P.node1('rcp', x.i, k))


def _pm_values(ch, Bq, U2, V3, Z):
    """PM values (u2, u3, x, y, c12, c13, c23) of a chart point (not HR); swap of labels to PM"""
    e, G, iu = Bq['e'], Bq['G'], Bq['iu']
    U3 = iu * U2 + G * V3
    u2v, u3v = e * U2, e * U3
    if ch == 'O':
        xv, yv, c12v, c13v, c23v = Z[0], Z[1], Z[2], Z[3], Z[4]
    elif ch == 'S':
        dd = e * Bq['s']
        xv, yv, c12v, c13v, c23v = dd * Z[0], dd * Z[1], dd * Z[2], dd * Z[3], dd * Z[4]
    elif ch == 'Oa':
        a = sq(e) * sq(U2)
        xv, yv, c12v, c13v, c23v = a * Z[0], a * Z[1], a * Z[2], a * Z[3], a * Z[4]
    elif ch in ('OaNp', 'OaNm'):
        x0 = 1 if ch == 'OaNp' else -1
        a = sq(e) * sq(U2)
        xv, yv = a * (G * Z[0] + x0), a * (G * Z[1] + x0)
        c12v, c13v, c23v = a * Z[2], a * Z[3], a * Z[4]
    else:
        raise ValueError(ch)
    return u3v, u2v, yv, xv, c13v, c12v, c23v


def kill_prog_full(ch):
    if ch not in CHARTS:
        raise ValueError(ch)
    domf = None
    P = LN.Prog()
    Bq = LN.base_trace(P)
    U2, V3 = LN.pv(P, 3), LN.pv(P, 4)
    n = LN.NF[ch]
    Z = [LN.fv(P, j) for j in range(n)]
    T, kTn = Bq['T'], Bq['kTn']
    CHK = {k: Bq[k].i for k in ('e', 's', 'v', 'S', 'C', 'Pv', 'Qv', 'G', 'm1', 'dl', 'm2', 'm3', 't', 'T', 'tau3', 'kTn',
                                'e2')}
    CHK['U2'], CHK['V3'] = U2.i, V3.i
    if ch == 'S':
        e, s, G, iu = Bq['e'], Bq['s'], Bq['G'], Bq['iu']
        m1, m2, m3 = Bq['m1'], Bq['m3'], Bq['m2']                 # PM masses (m1, m3v, m2v)
        X, Y, C12, C13, C23 = Z[0], Z[1], Z[2], Z[3], Z[4]
        U3 = iu * U2 + G * V3
        u2, u3 = e * U3, e * U2                                   # PM u-values (unscaled)
        dd = e * s
        dd2 = sq(dd)
        dd3 = dd2 * dd
        u2s, u3s, Ys, Xs = sq(u2), sq(u3), sq(Y), sq(X)
        A1 = u3s * (1 - dd3 * cube(Y))
        DENS = [u2s, u3s, A1, Ys, Xs]
        ru2s, ru3s, rA1, rYs, rXs = (rcp(P, d, k + 1) for k, d in enumerate(DENS))
        B1nS = (cube(C13) * m1 * u2s * u3s * (u2s - 1) + dd3 * (cube(C13) * m2 * u3s * cube(Y) * (u2s - 1))
                + dd3 * (cube(C12) * m3 * u2s * cube(Y) * (u3s - 1)) + cube(C23) * m3 * u2s * (u2s - u3s))
        McS = m2 * cube(C13) * (u2s - 1) * ru2s + m3 * cube(C12) * (u3s - 1) * ru3s
        M5 = -((B1nS * ru2s) * rA1) - McS
        L0 = m2 * cube(C13) * (u2s * rYs - dd2 * ru2s) + m3 * cube(C12) * (u3s * rXs - dd2 * ru3s)
        num = cube(e) * sq(s) + m2 * u2s * Y + m3 * u3s * X
        R = ru3s
        head = [M5, A1, u2s, u3s, Ys, Xs]
        CHK.update(pu2=u2.i, pu3=u3.i, dd=dd.i, u2s=u2s.i, u3s=u3s.i, Ys=Ys.i, Xs=Xs.i, A1=A1.i, ru2s=ru2s.i,
                   ru3s=ru3s.i, rA1=rA1.i, rYs=rYs.i, rXs=rXs.i, B1nS=B1nS.i, McS=McS.i, M5S=M5.i, L0S=L0.i,
                   numS=num.i)
        lay = {'M5': 0, 'A1': 1, 'nz': [2, 3, 4, 5], 'nzT2': [2, 3], 'K0': 6}
        domf = (lambda: [1 - dd3 * cube(X)])
    elif ch in ('OaNp', 'OaNm'):
        x0 = 1 if ch == 'OaNp' else -1
        e, G, iu, Pv = Bq['e'], Bq['G'], Bq['iu'], Bq['Pv']
        m1, m2, m3 = Bq['m1'], Bq['m3'], Bq['m2']                 # PM masses (m1, m3v, m2v)
        m2v, m3v = Bq['m2'], Bq['m3']
        Xp, Yp, C12, C13, C23 = Z[0], Z[1], Z[2], Z[3], Z[4]
        U3 = iu * U2 + G * V3
        u2, u3 = e * U3, e * U2                                   # PM u-values
        e2 = sq(e)
        a = e2 * sq(U2)
        Xq, Yq = G * Xp + x0, G * Yp + x0                          # X', Y'
        x, y = a * Yq, a * Xq                                       # PM x, y
        c12, c13, c23 = a * C13, a * C12, a * C23                    # PM c12, c13, c23
        u2s, u3s, Yqs, Xqs = sq(u2), sq(u3), sq(Yq), sq(Xq)
        A1 = u3s * (1 - cube(x))
        DENS = [u2s, u3s, A1, Yqs, Xqs]
        ru2s, ru3s, rA1, rYqs, rXqs = (rcp(P, d, k + 1) for k, d in enumerate(DENS))
        B1n = (cube(c12) * m1 * u2s * u3s * (u2s - 1) + cube(c12) * m2 * u3s * cube(x) * (u2s - 1)
               + cube(c13) * m3 * u2s * cube(x) * (u3s - 1) + cube(c23) * m3 * u2s * (u2s - u3s))
        Mc = m2 * cube(c12) * (u2s - 1) * ru2s + m3 * cube(c13) * (u3s - 1) * ru3s
        M5 = -((B1n * ru2s) * rA1) - Mc
        W = 2 * (iu * (U2 * V3)) + G * sq(V3)
        numh = e + a * x0 * (-(a * Pv) + m3v * e2 * W) + a * (m3v * u2s * Yp + m2v * a * Xp)
        L0 = (m3v * a * cube(C13) * (-(2 * (a * e2 * W)) + G * sq(e2) * sq(W) - sq(a) * (2 * x0 * Yp + G * sq(Yp)))
              * ru2s * rYqs
              - m2v * sq(a) * cube(C12) * (2 * x0 * Xp + G * sq(Xp)) * rXqs)
        num = numh
        R = ru3s
        head = [M5, A1, u2s, u3s, Yqs, Xqs]
        CHK.update(pu2=u2.i, pu3=u3.i, aN=a.i, Xq=Xq.i, Yq=Yq.i, px=x.i, py=y.i, pc12=c12.i, pc13=c13.i, pc23=c23.i,
                   u2s=u2s.i, u3s=u3s.i, Yqs=Yqs.i, Xqs=Xqs.i, A1=A1.i, ru2s=ru2s.i, ru3s=ru3s.i, rA1=rA1.i,
                   rYqs=rYqs.i, rXqs=rXqs.i, B1n=B1n.i, Mc=Mc.i, M5=M5.i, W=W.i, numh=numh.i, L0res=L0.i)
        lay = {'M5': 0, 'A1': 1, 'nz': [2, 3, 4, 5], 'nzT2': [2, 3], 'K0': 6}
    elif ch != 'HR':
        m1, m2, m3 = Bq['m1'], Bq['m3'], Bq['m2']                 # PM masses (m1, m3v, m2v)
        u2, u3, x, y, c12, c13, c23 = _pm_values(ch, Bq, U2, V3, Z)
        u2s, u3s, xs, ys = sq(u2), sq(u3), sq(x), sq(y)
        A1 = u3s * (1 - cube(x))
        DENS = [u2s, u3s, A1, xs, ys]
        ru2s, ru3s, rA1, rxs, rys = (rcp(P, d, k + 1) for k, d in enumerate(DENS))
        B1n = (cube(c12) * m1 * u2s * u3s * (u2s - 1) + cube(c12) * m2 * u3s * cube(x) * (u2s - 1)
               + cube(c13) * m3 * u2s * cube(x) * (u3s - 1) + cube(c23) * m3 * u2s * (u2s - u3s))
        Mc = m2 * cube(c12) * (u2s - 1) * ru2s + m3 * cube(c13) * (u3s - 1) * ru3s
        M5 = -((B1n * ru2s) * rA1) - Mc
        L0 = Mc - m2 * cube(c12) * (1 - u2s * rxs) - m3 * cube(c13) * (1 - u3s * rys)
        num = m1 + m2 * u2s * x + m3 * u3s * y
        R = ru3s
        head = [M5, A1, u2s, u3s, xs, ys]
        CHK.update(pu2=u2.i, pu3=u3.i, px=x.i, py=y.i, pc12=c12.i, pc13=c13.i, pc23=c23.i, u2s=u2s.i, u3s=u3s.i,
                   xs=xs.i, ys=ys.i, A1=A1.i, ru2s=ru2s.i, ru3s=ru3s.i, rA1=rA1.i, rxs=rxs.i, rys=rys.i, B1n=B1n.i,
                   Mc=Mc.i, M5=M5.i, L0=L0.i, num=num.i)
        lay = {'M5': 0, 'A1': 1, 'nz': [2, 3, 4, 5], 'nzT2': [2, 3], 'K0': 6}
        domf = (lambda: [1 - cube(y), 1 - y * (rys * rys)])
    else:
        e2, G, m1, m2, m3, iu, Pv = Bq['e2'], Bq['G'], Bq['m1'], Bq['m2'], Bq['m3'], Bq['iu'], Bq['Pv']
        X, Yp, C12, C13 = Z[0], Z[1], Z[2], Z[3]
        U3 = iu * U2 + G * V3
        Yv = X + G * Yp
        U2s, U3s, Xs, Yvs = sq(U2), sq(U3), sq(X), sq(Yv)
        DENS = [U2s, U3s, e2, Xs, Yvs]
        iU2s, iU3s, ie2, iXs, iYvs = (rcp(P, d, k + 1) for k, d in enumerate(DENS))
        t12, t13 = m2 * cube(C12), m3 * cube(C13)
        num = m1 + e2 * X * (-(Pv * U2s) + 2 * (iu * (m3 * (U2 * V3))) + G * (m3 * sq(V3))) + e2 * (m3 * (U3s * Yp))
        L0 = -((t12 * iU2s + t13 * iU3s) * ie2) + sq(G) * (e2 * (t12 * (U2s * iXs) + t13 * (U3s * iYvs)))
        R = ie2 * iU2s
        head = [U2s, U3s, e2, Xs, Yvs]
        CHK.update(U3=U3.i, Yv=Yv.i, U2s=U2s.i, U3s=U3s.i, Xs=Xs.i, Yvs=Yvs.i, iU2s=iU2s.i, iU3s=iU3s.i, ie2=ie2.i,
                   iXs=iXs.i, iYvs=iYvs.i, num=num.i, L0=L0.i)
        lay = {'nz': [0, 1, 2, 3, 4], 'K0': 5}
    K3 = kTn * L0 - T * num
    K3f = -(kTn * L0) - T * num
    Rk = [None] * (KMAX + 1)
    Ks, Kfs = [K3], [K3f]
    pw = None
    kmx = KMAX if ch in ('HR', 'OaNp', 'OaNm') else KLOW      # v5e
    for k in range(1, kmx + 1):
        pw = R if pw is None else pw * R
        Ks.append(K3 * pw)
        Kfs.append(K3f * pw)
        if k >= 2:
            CHK['pw%d' % k] = pw.i              # pw1 = R itself (ru3s / R node)
        CHK['K3R%d' % k] = Ks[-1].i
        CHK['K3fR%d' % k] = Kfs[-1].i
    CHK.update(K3=K3.i, K3f=K3f.i, R=R.i)
    if kmx < KMAX:                                            # v5e: places of k = 5 .. 8 repeat k = KLOW; output 0 = M5 / e^6
        Ks += [Ks[-1]] * (KMAX - kmx)
        Kfs += [Kfs[-1]] * (KMAX - kmx)
        re2 = rcp(P, Bq['e2'], len(DENS) + 1)
        DENS = list(DENS) + [Bq['e2']]
        M5E = ((head[0] * re2) * re2) * re2
        head = [M5E] + list(head[1:])
        CHK.update(re2=re2.i, M5E=M5E.i)
    KO = [h.i for h in head] + [z.i for z in Ks] + [z.i for z in Kfs]
    if domf is not None:
        DOMS = domf()
        lay['DOM'] = []
        for j, DOM in enumerate(DOMS):
            KO.append(DOM.i)
            lay['DOM'].append(len(KO) - 1)
            CHK['DOM' if j == 0 else 'DOM%d' % (j + 1)] = DOM.i
    if ch == 'Oa':
        Z1s, Z0s = sq(Z[1]), sq(Z[0])
        KO += [Z1s.i, Z0s.i]
        lay['nz'] = [2, 3, len(KO) - 2, len(KO) - 1]
        CHK.update(Z1s=Z1s.i, Z0s=Z0s.i)
    lay['Kf0'] = lay['K0'] + KMAX + 1                         # positions as in v5
    lay['KMAX'] = kmx
    del Rk
    return P.nodes, KO, CHK, [d.i for d in DENS], lay


def kill_prog(ch):
    KP, KO, _, _, _ = kill_prog_full(ch)
    return KP, KO


_CACHE = {}


def _prog(ch):
    if (ch, LN.SC) not in _CACHE:
        _CACHE[(ch, LN.SC)] = kill_prog_full(ch)
    return _CACHE[(ch, LN.SC)]


def seeds_for(ly, ch, rec, pins, deg=None, q=None):
    """seed pairs for the record: seed 0 = 1/3, then 1/d at the tube centre (inv_newton of total degree deg, default
    NECK1H_SEED_DEG or the layout degree; coefficients rounded to the 2^-q grid when q > 0) for d in DENS"""
    KP, KO, CHK, DENS, lay = _prog(ch)
    s3 = B.mk(ly, *LN.SEED3)[0]
    cen, _ = B.mkAll(ly, rec['cen'])
    dummy = [s3] + [B.cst(ly.ONE, 0)] * len(DENS)
    res, _ = B.evalP(ly, KP, list(cen), pins, dummy)
    seeds = [LN.SEED3]
    dg = deg if deg else (SEED_DEG if SEED_DEG > 0 else ly.d)
    qq = SEED_Q if q is None else q
    for k in DENS:
        dm = B.nodeAt(res, k)
        sd = LN.inv_newton(ly, LN.trunc_deg(ly, (dm[0], dm[1]), dg), dg)
        if qq > 0:
            sd = LN.round_pair(ly, sd, qq)
        seeds.append((sd[0], sd[1]))
    return seeds


def best_ge(ly, x):
    if x[2] >= ly.HALF:
        return 0
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    R = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0) + x[3]
    l = math.isqrt(r0 * r0 + i0 * i0) - R
    return l if l > 0 else 0


def model_diag(ly, x):
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    R = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0) + x[3]
    sc = float(2 ** ly.SC)
    return math.isqrt(r0 * r0 + i0 * i0) / sc, R / sc, x[2] < ly.HALF


def _ge_atom(ly, outs, k):
    l = best_ge(ly, outs[k])
    if l and RB2.kaB(ly, outs, ('ge', ('out', k), l)):
        return ('ge', ('out', k), l)
    return None


def kill_report(ly, ch, rec, pins):
    """dict with eval flag, T2 atoms (or None), K atoms (or None), best k, and per-output diagnostics"""
    KP, KO, CHK, DENS, lay = _prog(ch)
    outs, g = RB2.tubeOutsT(ly, KP, KO, rec['cen'], rec['rad'], pins, rec['seed'])
    rep = {'eval': g, 'T2': None, 'K': None, 'k': None, 'diag': [model_diag(ly, o) for o in outs] if g else []}
    if not g:
        return rep
    nz = [_ge_atom(ly, outs, k) for k in lay['nz']]
    dom = []
    if 'DOM' in lay:
        cand = [_ge_atom(ly, outs, k) for k in lay['DOM']]
        dom = [next((a for a in cand if a is not None), None)]
    rep['dom'] = (dom[0] is not None) if dom else None
    if dom and dom[0] is None:
        return rep
    if ch != 'HR':
        im = ('imNe', ('out', lay['M5']))
        a1 = _ge_atom(ly, outs, lay['A1'])
        nzT2 = [_ge_atom(ly, outs, k) for k in lay['nz']]          # v5: all four (pieces: hTnz needs X.x, X.y != 0)
        if RB2.kaB(ly, outs, im) and a1 and all(nzT2):
            rep['T2'] = [im, a1] + nzT2 + dom
    if all(nz):
        best = None
        for k in range(lay['KMAX'] + 1):
            a = _ge_atom(ly, outs, lay['K0'] + k)
            b = _ge_atom(ly, outs, lay['Kf0'] + k)
            if a and b:
                ca = model_diag(ly, outs[lay['K0'] + k])[0]
                cb = model_diag(ly, outs[lay['Kf0'] + k])[0]
                marg = min(a[2] / (ca * 2 ** ly.SC), b[2] / (cb * 2 ** ly.SC))
                if best is None or marg > best[0]:
                    best = (marg, k, a, b)
        if best is not None:
            rep['K'] = [best[2], best[3]] + nz + dom
            rep['k'] = best[1]
            rep['Kmargin'] = best[0]
    return rep


def atoms_for(ly, ch, rec, pins, prefer='K'):
    rep = kill_report(ly, ch, rec, pins)
    if prefer == 'T2':
        return rep['T2'] or rep['K']
    return rep['K'] or rep['T2']


SEED_DEGS = [int(v) for v in os.environ.get('NECK1H_SEED_DEGS', '2,4,6,0').split(',') if v.strip()]


def kill_record(ly, ch, rec, pins, prefer='K', degs=None, q=30):
    """(seeds, atoms) for one F record, smallest seed degree first (degs, default NECK1H_SEED_DEGS = 2,4,6,0; 0 = the
    layout degree; seeds rounded to 2^-q): the first degree with a whole-tube kill wins; (last seeds, None) if none"""
    seeds = None
    for dg in (degs or SEED_DEGS):
        seeds = seeds_for(ly, ch, rec, pins, deg=dg if dg > 0 else ly.d, q=q)
        r2 = dict(rec)
        r2['seed'] = seeds
        at = atoms_for(ly, ch, r2, pins, prefer)
        if at is not None:
            return seeds, at
    return seeds, None
