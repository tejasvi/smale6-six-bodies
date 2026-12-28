#!/usr/bin/env python3
"""ck_v6.py = ck_v4.py (weights S, W, O, inverse I) + the weight U (k = e U2, w = 2) + exclusion pieces of ROUTE H (Hoelder, size form; formulas of ln_ptm_w.py prog_R, copied by calling its _n2)
and of M (route T2) for the weights S (w 0), O (w 1), U (w 2).  h_body(wt): outputs  0 Nq = c N2,  1 1 - x^3,  2 c B2,  3 EN = c1 Nq - c0 (1 - x^3),  4 N2 :
  mu = -(1 - x^3) / Nq,  Bq = c B2 / Nq,  Eq = c0 mu + c1 = EN / Nq,  M = N2 / (1 - x^3) (route T2: Im M not 0).
  route H: |mu| < al, |Eq| < ep, |Bq| >= be, (9 + al) al^3 ep^3 < be (24 + 9 al)^3."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for _p in (HERE,):
    if _p not in sys.path:
        sys.path.append(_p)
import ck_v4 as C4  # noqa: E402
import ln_ptm_w as LW  # noqa: E402
SR, LN, DL = C4.SR, C4.LN, C4.DL
WN = {'S': 0, 'O': 1, 'U': 2}
KW = dict(C4.KW)


def vars_(P):
    B, f, Q, Br, U3 = C4.base(P)
    V = dict(e=B['e'], s=B['s'], G=B['G'], m2=B['m2'], m3=B['m3'], U2=f[0], U3=U3, x=f[2], y=f[3], a=f[4], b=f[5], h=f[6])
    return B, V, Q, Br


def build(P, wt):
    if wt != 'U':
        return C4.build(P, wt)
    B, V, Q, Br = vars_(P)
    R = LW.rows_W(V, 2)
    s, U2, U3, x, y, a3, b3 = B['s'], V['U2'], V['U3'], V['x'], V['y'], (V['a'] * V['a']) * V['a'], (V['b'] * V['b']) * V['b']
    A, T3 = U2 * U2, U3 * U3
    n2, n3 = V['m2'] * U2, V['m3'] * U3
    L = U2 * (n2 * ((x * a3) * (A - A * (x * x))) + n3 * ((y * b3) * (T3 - A * (y * y))))
    nu = (s * s) * s + U2 * (n2 * (A * x) + n3 * (T3 * y))
    q, r = B['kTn'] * L, B['T'] * nu
    return [Q, Br] + list(R), [q - r, -(q + r), U2, U3, x, y]


def h_out(P, wt):
    B, V, _, _ = vars_(P)
    w = WN[wt]
    e, s, G, m1, m2, m3, U2, U3, x, y = B['e'], B['s'], B['G'], B['m1'], V['m2'], V['m3'], V['U2'], V['U3'], V['x'], V['y']
    e2, A, Bb, pa, pb, xs, ys, e3, k3, x3, a3, b3, t1, mx, t3, a3b = LW._n2(B, V, w)
    N2 = t1 * (m1 * pa + m3) + mx * (a3b + t3)
    B2 = t1 * (m1 * pa + m3 * x3) + mx * (a3b * x3 + t3)
    c = m1 if w == 0 else e if w == 1 else e * k3
    Nq = c * N2
    ke = e2 * s if w == 0 else e if w == 1 else e2 * U2
    px, py = (ke * U3) * y, (ke * U2) * x
    c12, c13 = V['b'] * px, V['a'] * py
    c23 = ((ke * U2) * U3) * ((x * y) * V['h'])
    c0 = (m1 * m3) * c12 + (m1 * m2) * c13 + (m2 * m3) * c23
    c1 = m1 + m3 * px + m2 * py
    D1 = 1 - x3
    return [Nq, D1, c * B2, c1 * Nq - c0 * D1, N2]


def _prog(outs_of, wt):
    P = LN.Prog()
    o = [k for k in outs_of(P, wt) if k is not None]
    nodes, rm = SR.prune(P.nodes, [r.i for r in o])
    return nodes, [rm[r.i] for r in o]


def body(wt):
    FP, FO = _prog(lambda P, w: build(P, w)[0], wt)
    return SR.link(FP, FO, 7)


def kill_body(wt):
    FP, FO = _prog(lambda P, w: build(P, w)[1][:6], wt)
    b, ob, N = SR.link(FP, FO, 7)
    return b, ob[:len(FO)], N


def h_body(wt):
    FP, FO = _prog(h_out, wt)
    b, ob, N = SR.link(FP, FO, 7)
    return b, ob[:len(FO)], N


