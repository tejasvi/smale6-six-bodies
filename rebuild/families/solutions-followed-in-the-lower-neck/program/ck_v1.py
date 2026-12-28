#!/usr/bin/env python3
"""ck_v1"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

import ses_fact_v1 as SF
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
if __name__ == '__main__':
    for wt in 'SWO':
        b, o, N = body(wt)
        kb, ko, kn = kill_body(wt)
        print(wt, 'N', N, 'rows body', len(b), 'products', sum(1 for t in b if t[0] == 'mul'), '| exclusion body', len(kb), 'products', sum(1 for t in kb if t[0] == 'mul'), 'N', kn)
