#!/usr/bin/env python3
"""ck_v4.py = ck_v3.py with d = e^2 instead of 2^-6 in weight I (x / u2 of the large zeros goes like 1 / e^2, so p, q are nearly constant on a slab; the factor e^2 / d is 1); = ck_v3.py = ck_v2.py with the power of e in om of weight W corrected (e^4); = ck_v1.py + (1) weight 'I' for LARGE zeros (x / u2 about 100: O_40 .. O_47): inverse unknowns with d = 2^-6:  xi = 1 / (d p), eta = 1 / (d q), a = d p al, b = d q be, h = d p q ga  (k = 1), i.e. x = u2 / (d p), c12 = u2 al,
c13 = u3 be, c23 = c12 c13 .. ; rows (same equations, multiplied by powers of p, q):
   al^2 k2 (d^2 p^2 - 1) = 1,  be^2 k3 (d^2 q^2 - 1) = 1,  ga^2 (U2^2 - U3^2) (q^2 - p^2) = 1,  m2 U2 q^3 + m3 U3 p^3 + G d^3 p^3 q^3 = 0,
   U2 M2 al^3 (d^2 e^2 U2^2 p^2 - 1) + m3 U3 be^3 (d^2 e^2 U3^2 q^2 - 1) + (e^2 / d) m3 U2^3 U3 ga^3 (U2^2 p^2 - U3^2 q^2) = 0
   exclusion:  L0 = m2 U2 al^3 (d^2 e^2 U2^2 p^2 - 1) + m3 U3 be^3 (d^2 e^2 U3^2 q^2 - 1),  num / e = G + (e^2 / d) (m2 U2^3 q + m3 U3^3 p) / (p q): multiplied by p q.
(2) M5 for the route 'M5 not real' in all weights: with x^3 = k^3 e^3 U2^3 xi^3, R = m3 U3 eta^3, and the row f4:  N5 = (1 - x^3) (m2 U2 xi^3 a^3 k2 + R b^3 k3) - e^2 U2^3 xi^3 R ( e (a^3 k2 - b^3 k3) + h^3 (U2^2 - U3^2) c ),
   M5 = N5 / (1 - x^3) x (a positive power of e, s, k); outputs 6 = N5, 7 = 1 - x^3.  See m5_check() for the comparison with raw_rows_v1."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import ck_v1 as C1  # noqa: E402
SR, LN, KW1 = C1.SR, C1.LN, C1.KW
DL = 6                                             # d = 2^-DL
KW = dict(KW1)


def base(P):
    B = LN.base_trace(P)
    f = [LN.fv(P, j) for j in range(7)]
    U2, V3 = f[:2]
    Q, w = LN.u_parts(B, U2)
    Br = B['m3'] * B['Tp'] * V3 + B['Tp'] + U2 * w
    U3 = B['iu'] * U2 + B['G'] * V3
    return B, f, Q, Br, U3


def build(P, wt):
    if wt != 'I':
        R, KK = C1.build(P, wt)
        # M5 pieces: scale so that row 4 reads m2 U2 xi^3 + m3 U3 eta^3 = - n4 with n4 = 1 (S), s^3 (W), G (O)
        B, f, _, _, U3 = base(P)
        U2, _, x, y, a, b, h = f
        e2, G, e = B['e2'], B['G'], B['e']
        u, t = U2 * U2, U3 * U3
        k2, k3 = 1 - e2 * u, 1 - e2 * t
        a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
        x3, y3 = (x * x) * x, (y * y) * y
        P2, Rr = (B['m2'] * U2) * x3, (B['m3'] * U3) * y3
        U23 = (u * U2) * x3
        s3 = B['s2'] * B['s']
        if wt == 'S':       # x^3 = e^6 s^3 U2^3 xi^3;  A4 = e^4 s^3
            X3 = ((e2 * e) * G) * U23
            om = (e * G) * (a3 * k2 - b3 * k3) + h3 * (u - t)
            N5 = (1 - X3) * (P2 * (a3 * k2) + Rr * (b3 * k3)) - (e2 * U23) * (Rr * om)
        elif wt == 'W':     # xi_S = xi / s, h_S = s h:  x^3 = e^6 U2^3 xi^3; multiplied by s^3
            X3 = (e2 * (e2 * e2)) * U23
            om = (e2 * e2) * (a3 * k2 - b3 * k3) + h3 * (u - t)         # om_S = s^3 om  (ck_v2 had e^3 here: wrong)
            N5 = (1 - X3) * (P2 * (a3 * k2) + Rr * (b3 * k3)) - (e2 * U23) * (Rr * om)
        else:               # xi_S = xi / (e s), h_S = e s h:  x^3 = e^3 U2^3 xi^3; multiplied by G
            X3 = (e2 * e) * U23
            om = e * (a3 * k2 - b3 * k3) + h3 * (u - t)                 # om_S = G om
            N5 = (1 - X3) * (P2 * (a3 * k2) + Rr * (b3 * k3)) - (e2 * U23) * (Rr * om)
        return R, KK + [N5, 1 - X3]
    B, f, Q, Br, U3 = base(P)
    U2, _, p, q, a, b, g = f
    e, e2, m2, m3, G = B['e'], B['e2'], B['m2'], B['m3'], B['G']
    u, t, p2, q2 = U2 * U2, U3 * U3, p * p, q * q
    k2, k3 = 1 - e2 * u, 1 - e2 * t
    M2 = m2 + (B['e3'] * G) * u
    a3, b3, g3 = (a * a) * a, (b * b) * b, (g * g) * g
    d = u - t
    mu2, mu3 = m2 * U2, m3 * U3
    d2 = e2 * e2                                    # d = e^2
    dp, dq = d2 * p2, d2 * q2                       # d^2 p^2, d^2 q^2
    p3, q3 = p2 * p, q2 * q
    f1 = ((a * a) * k2) * (dp - 1) - 1
    f2 = ((b * b) * k3) * (dq - 1) - 1
    f3 = ((g * g) * d) * (q2 - p2) - 1
    f4 = mu2 * q3 + mu3 * p3 + (G * (d2 * e2)) * (p3 * q3)
    px, py = a3 * ((e2 * u) * dp - 1), b3 * ((e2 * t) * dq - 1)
    f5 = (U2 * M2) * px + mu3 * py + (mu3 * (u * U2)) * (g3 * (u * p2 - t * q2))
    L0 = (mu2 * px + mu3 * py) * (p * q)
    nu = G * (p * q) + ((mu2 * u) * q + (mu3 * t) * p)
    kT, T = B['kTn'], B['T']
    K, Kf = kT * L0 - T * nu, -(kT * L0) - T * nu
    return [Q, Br, f1, f2, f3, f4, f5], [K, Kf, U2, U3, p, q, None, None]


def prog(wt, kill=False):
    P = LN.Prog()
    R, KK = build(P, wt)
    o = [k for k in KK if k is not None] if kill else R
    nodes, rm = SR.prune(P.nodes, [r.i for r in o])
    return nodes, [rm[r.i] for r in o]


def body(wt):
    FP, FO = prog(wt)
    return SR.link(FP, FO, 7)


def kill_body(wt):
    FP, FO = prog(wt, True)
    b, ob, N = SR.link(FP, FO, 7)
    return b, ob[:len(FO)], N


