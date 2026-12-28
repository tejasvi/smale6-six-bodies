#!/usr/bin/env python3
"""ck_v1.py: COMPACT w-FREE rows of the lower neck with a weight k:  x = k e U2 xi, y = k e U3 eta, c12 = a x, c13 = b y, c23 = k e U2 U3 xi eta h,  U3 = i U2 + G V3.
Unknowns U2, V3, xi, eta, a, b, h (+ r = 1/3), N = 8; pins e, s = q^4, v; G = e^3 s^3, M2 = m2 + e^3 G U2^2.
  Q(U2) = 0,  m3 Tp V3 + Tp + U2 w = 0                                    (root pair of the present kinds)
  a^2 (1 - e^2 U2^2) (1 - k^2 xi^2) = 1      b^2 (1 - e^2 U3^2) (1 - k^2 eta^2) = 1      h^2 (U2^2 - U3^2) (xi^2 - eta^2) = 1
  k^3 (m2 U2 xi^3 + m3 U3 eta^3) + G = 0
  U2 M2 xi a^3 (e^2 U2^2 - k^2 xi^2) + m3 U3 eta b^3 (e^2 U3^2 - k^2 eta^2) + e^2 m3 U2^3 U3 xi eta h^3 (U2^2 eta^2 - U3^2 xi^2) = 0
Weights, rows divided by their powers of e and s:   'S' k = e s  (row 4 / G, row 5 / e^2),   'W' k = e  (row 4 / e^3, row 5 / e^2),   'O' k = 1.
Exclusion (no division): L0 = m2 U2 xi a^3 (e^2 U2^2 - k^2 xi^2) + m3 U3 eta b^3 (e^2 U3^2 - k^2 eta^2), raw L0x = k e L0, num = e G + k e^3 (m2 U2^3 xi + m3 U3^3 eta); K = kTn L0x - T num, Kf = -(kTn L0x) - T num, divided by
  S: e^4 s,  W: e^4,  O: e.   Side quantities U2, U3, xi, eta."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import ses_fact_v1 as SF  # noqa: E402
SR, LN = SF.SR, SF.LN


def build(P, wt):
    B = LN.base_trace(P)
    U2, V3, x, y, a, b, h = [LN.fv(P, j) for j in range(7)]
    e, e2, s, s2, m2, m3, G = B['e'], B['e2'], B['s'], B['s2'], B['m2'], B['m3'], B['G']
    Q, w = LN.u_parts(B, U2)
    Br = m3 * B['Tp'] * V3 + B['Tp'] + U2 * w
    U3 = B['iu'] * U2 + G * V3
    u, t, x2, y2 = U2 * U2, U3 * U3, x * x, y * y
    k2, k3 = 1 - e2 * u, 1 - e2 * t
    M2 = m2 + (B['e3'] * G) * u
    a3, b3, h2 = (a * a) * a, (b * b) * b, h * h
    d = u - t
    mu2, mu3 = m2 * U2, m3 * U3
    cub = mu2 * (x2 * x) + mu3 * (y2 * y)
    if wt == 'S':
        kx, ky = (e2 * s2) * x2, (e2 * s2) * y2
        f4 = cub + 1
        gx, gy = u - s2 * x2, t - s2 * y2
        c3 = None
        nu0 = s2
    elif wt == 'W':
        kx, ky = e2 * x2, e2 * y2
        f4 = cub + s2 * s
        gx, gy = u - x2, t - y2
        c3 = None
        nu0 = s2 * s
    else:
        kx, ky = x2, y2
        f4 = cub + G
        gx, gy = e2 * u - x2, e2 * t - y2
        c3 = e2
        nu0 = G
    f1 = ((a * a) * k2) * (1 - kx) - 1
    f2 = ((b * b) * k3) * (1 - ky) - 1
    f3 = (h2 * d) * (x2 - y2) - 1
    px, py = (x * a3) * gx, (y * b3) * gy
    third = (mu3 * (u * U2)) * (((x * y) * (h2 * h)) * (u * y2 - t * x2))
    if c3 is not None:
        third = c3 * third
    f5 = (U2 * M2) * px + mu3 * py + third
    L0 = mu2 * px + mu3 * py
    sm = (mu2 * u) * x + (mu3 * t) * y
    nu = nu0 + (e2 * sm if wt == 'O' else sm)
    kT, T = B['kTn'], B['T']
    K, Kf = kT * L0 - T * nu, -(kT * L0) - T * nu
    return [Q, Br, f1, f2, f3, f4, f5], [K, Kf, U2, U3, x, y]


def prog(wt, kill=False):
    P = LN.Prog()
    R, KK = build(P, wt)
    o = KK if kill else R
    nodes, rm = SR.prune(P.nodes, [r.i for r in o])
    return nodes, [rm[r.i] for r in o]


def body(wt):
    FP, FO = prog(wt)
    return SR.link(FP, FO, 7)


def kill_body(wt):
    """exclusion outputs as a chart body on the same 8 inputs + 3 pins (r = the unknown 7); outputs K, Kf, U2, U3, xi, eta"""
    FP, FO = prog(wt, True)
    b, ob, N = SR.link(FP, FO, 7)
    return b, ob[:len(FO)], N


KW = {'S': lambda e, s: e * s, 'W': lambda e, s: e, 'O': lambda e, s: 1.}
