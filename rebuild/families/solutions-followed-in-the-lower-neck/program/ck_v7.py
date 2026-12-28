#!/usr/bin/env python3
"""ck_v7"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

import ck_v6 as C6
from ck_v6 import body, kill_body, h_body, KW, SR, LN, DL, vars_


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
