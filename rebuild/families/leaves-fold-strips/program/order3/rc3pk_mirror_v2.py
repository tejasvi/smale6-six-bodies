#!/usr/bin/env python3
"""The check of re-centred models of the Lean kit, number for number."""
import pk5_mirror_v1 as M

W5 = M.W5
KO = M.KO
SC = M.SC


def csel0(y):
    return y[0] - KO


def lsel(y, t):
    return M.kdig(y[1], W5[t]) - KO


def qsel(y, s, t):
    return M.kdig(y[2], W5[s] + W5[t]) - KO


def csel(y, u, s, t):
    return M.kdig(y[3 + u], W5[s] + W5[t]) - KO


def p3xvar(dt, t):
    return M.p3aff(dt, *[SC if u == t else 0 for u in range(5)])


def p3withE(x, e):
    return tuple(x[:8]) + (e,) + tuple(x[9:])


def p3affR(N, ls):
    return p3withE(M.p3aff(N // SC, *ls), 1)


def p3rowAff(ws, d, t):
    N = sum(ws(s) * d[s] for s in range(t + 1))
    return p3affR(N, [ws(s) if s <= t else 0 for s in range(5)])


def p3sum(m, f):
    acc = M.p3const(0)
    for i in range(m):
        acc = M.p3add(acc, f(i))
    return acc


def p3quadX(h, hs, qs, cs, d, qsl):
    return p3sum(5, lambda t: M.p3mul(h, hs, qs, cs, p3xvar(d[t], t), p3rowAff(lambda s: qsl(s, t), d, t)))


def p3cubX(h, hs, qs, cs, d, csl):
    return p3sum(5, lambda u: M.p3mul(h, hs, qs, cs, p3xvar(d[u], u), p3quadX(h, hs, qs, cs, d, lambda s, t: csl(u, s, t))))


def p3addE(x, e, okE):
    return tuple(x[:8]) + (x[8] + e,) + tuple(x[9:12]) + (x[12] and okE,)


def prec3(hP, d, y):
    h = [M.toNat(x) for x in hP]
    hs, qs, cs = M.toNat(M.hsum(hP)), M.toNat(M.qsum(hP)), M.toNat(M.csum(hP))
    v = M.p3const(csel0(y))
    v = M.p3add(v, p3affR(sum(lsel(y, t) * d[t] for t in range(5)), [lsel(y, t) for t in range(5)]))
    v = M.p3add(v, p3quadX(h, hs, qs, cs, d, lambda s, t: qsel(y, s, t)))
    v = M.p3add(v, p3cubX(h, hs, qs, cs, d, lambda u, s, t: csel(y, u, s, t)))
    v = M.p3add(v, M.p3const(0))
    return p3addE(v, y[8], y[12])


def rec_guard(hP, fast=True):
    return (all(x >= 0 for x in hP) and M.hsum(hP) >= 0 and M.qsum(hP) >= 0 and M.csum(hP) >= 0
            and (not fast or all(M.toNat(x) < 2 ** 81 for x in hP)))


def rec_mag(hP, d, y, fast=True):
    p = prec3(hP, d, y)
    ok = rec_guard(hP, fast) and bool(p[12])
    return ok, M.p3mag([M.toNat(x) for x in hP], p)
