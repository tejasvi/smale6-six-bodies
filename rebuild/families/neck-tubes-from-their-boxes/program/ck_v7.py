#!/usr/bin/env python3
"""ck_v7.py = ck_v6.py + REDUCED EXCLUSION where xi (x) or eta (y) runs through 0 in the box (weight S, k = e s).  With g_x = u - s^2 xi^2, g_y = t - s^2 eta^2, c = u eta^2 - t xi^2 (u = U2^2, t = U3^2), A6 = e^3 G, M2 = m2 + A6 u,
rows 4 and 5 give at a zero:   nu = m2 U2 xi g_x + m3 U3 eta g_y,   L0 = - xi U2 u ( A6 a^3 g_x + m3 U3 eta h^3 c ),
  K / xi  = kTn L1 - T N1,  L1 = - U2 u (A6 a^3 g_x + m3 U3 eta h^3 c),  N1 = m2 U2 g_x - b (k3 (1 - E eta^2))^2 ( U2 M2 a^3 g_x + m3 U3 u U2 eta h^3 c )
  K M2 / (eta m3 U3) = kTn L2 - T N2,  L2 = A6 u b^3 g_y - m2 u U2 xi h^3 c,  N2 = M2 g_y - m2 a (k2 (1 - E xi^2))^2 ( b^3 g_y + u U2 xi h^3 c )
(1 / b^3 = b (k3 (1 - E eta^2))^2 by row 2, 1 / a^3 likewise by row 1).  So K = 0 or Kf = 0 at a state (xi, eta not 0) is excluded by K / xi and Kf / xi not 0, although xi = 0 lies in the box.
red_body(which): 'x' -> outputs K/xi, Kf/xi, U2, U3, eta, eta;  'y' -> K M2/(eta m3 U3), Kf .., U2, U3, xi, xi."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import ck_v6 as C6  # noqa: E402
from ck_v6 import body, kill_body, h_body, KW, SR, LN, DL, vars_  # noqa: E402,F401


def _red(P, which):
    B, V, _, _ = vars_(P)
    e2, s2, G, m2, m3, U2, U3, x, y, a, b, h = B['e2'], B['s2'], B['G'], V['m2'], V['m3'], V['U2'], V['U3'], V['x'], V['y'], V['a'], V['b'], V['h']
    u, t = U2 * U2, U3 * U3
    k2, k3 = 1 - e2 * u, 1 - e2 * t
    E = e2 * s2
    A6 = B['e3'] * G
    M2 = m2 + A6 * u
    x2, y2 = x * x, y * y
    gx, gy, c = u - s2 * x2, t - s2 * y2, u * y2 - t * x2
    a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
    kT, T = B['kTn'], B['T']
    if which == 'x':
        w = (m3 * U3) * (y * (h3 * c))
        L1 = -((U2 * u) * (A6 * (a3 * gx) + w))
        kk = k3 * (1 - E * y2)
        N1 = (m2 * U2) * gx - (b * (kk * kk)) * (U2 * (M2 * (a3 * gx) + u * w))
        o = y
    else:
        w = (u * U2) * (x * (h3 * c))
        L1 = (A6 * u) * (b3 * gy) - m2 * w
        kk = k2 * (1 - E * x2)
        N1 = M2 * gy - (m2 * a) * ((kk * kk) * (b3 * gy + w))
        o = x
    q, r = kT * L1, T * N1
    return [q - r, -(q + r), U2, U3, o, o]


def red_body(which):
    P = LN.Prog()
    o = _red(P, which)
    nodes, rm = SR.prune(P.nodes, [r.i for r in o])
    b, ob, N = SR.link(nodes, [rm[r.i] for r in o], 7)
    return b, ob[:len(o)], N
