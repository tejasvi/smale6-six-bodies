#!/usr/bin/env python3
"""ck_v4"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

import ck_v1 as C1
SR, LN, KW1 = C1.SR, C1.LN, C1.KW
DL = 6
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
        if wt == 'S':
            X3 = ((e2 * e) * G) * U23
            om = (e * G) * (a3 * k2 - b3 * k3) + h3 * (u - t)
            N5 = (1 - X3) * (P2 * (a3 * k2) + Rr * (b3 * k3)) - (e2 * U23) * (Rr * om)
        elif wt == 'W':
            X3 = (e2 * (e2 * e2)) * U23
            om = (e2 * e2) * (a3 * k2 - b3 * k3) + h3 * (u - t)
            N5 = (1 - X3) * (P2 * (a3 * k2) + Rr * (b3 * k3)) - (e2 * U23) * (Rr * om)
        else:
            X3 = (e2 * e) * U23
            om = e * (a3 * k2 - b3 * k3) + h3 * (u - t)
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
    d2 = e2 * e2
    dp, dq = d2 * p2, d2 * q2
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


if __name__ == '__main__':
    for wt in 'SWOI':
        b, o, N = body(wt)
        kb, ko, kn = kill_body(wt)
        print(wt, 'N', N, 'rows body', len(b), 'products', sum(1 for t in b if t[0] == 'mul'), '| exclusion body', len(kb), 'outputs', len(ko))
