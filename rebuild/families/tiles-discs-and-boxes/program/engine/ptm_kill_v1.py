#!/usr/bin/env python3

from math import isqrt
import ptm_ref_v1 as R

def conj_r(x):
    return (x[0], -x[1], x[2], x[3])

def dig0(ly, P):
    return ((P + ly.HALF) % (1 << ly.s)) - ly.HALF

def l1n(ly, P):
    q = P + ly.BIASKF
    if q < 0:
        q = 0
    return R.absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS

def hiv(ly, x):
    return l1n(ly, x[0]) + l1n(ly, x[1]) + x[3]

def _rr(ly, x):
    r0, i0 = abs(dig0(ly, x[0])), abs(dig0(ly, x[1]))
    Rr = max(l1n(ly, x[0]) + l1n(ly, x[1]) - (r0 + i0), 0) + x[3]
    return r0, i0, Rr

def lo_ok(ly, x, l):
    r0, i0, Rr = _rr(ly, x)
    t = l + Rr
    return x[2] < ly.HALF and t * t <= r0 * r0 + i0 * i0

def lo_best(ly, x):

    r0, i0, Rr = _rr(ly, x)
    if not x[2] < ly.HALF:
        return 0
    return max(isqrt(r0 * r0 + i0 * i0) - Rr, 0)

def im_gt(ly, x, T):
    i0 = abs(dig0(ly, x[1]))
    return x[2] < ly.HALF and max(l1n(ly, x[1]) - i0, 0) + x[3] + T < i0

def kill_test(ly, dU, A1, M5, L0, Nm, k):
    test, lM5, lL0, lNum = k
    if test == 1:
        return lo_ok(ly, A1, 1) and im_gt(ly, M5, 0)
    if test == 2:
        return lo_ok(ly, A1, 1) and lo_ok(ly, M5, lM5) and dU <= 9 * lM5
    if test == 3:
        p, ok = R.cm_mul(ly, Nm, conj_r(L0))
        return ok and im_gt(ly, p, 0)
    if test == 4:
        return Nm[2] < ly.HALF and lo_ok(ly, L0, lL0) and hiv(ly, Nm) < 9 * lL0
    if test == 5:
        return (lo_ok(ly, A1, 1) and 0 < lL0 and lo_ok(ly, L0, lL0) and lo_ok(ly, M5, lM5) and lo_ok(ly, Nm, lNum)
                and dU * hiv(ly, L0) <= lM5 * lNum)
    return False

def kill_eval(ly, KP, KO, cenD, rad, pins, seedD):
    cen = [R.cm_mk(ly, *p) for p in cenD]
    seeds = [R.cm_mk(ly, *p) for p in seedD]
    ok = all(c[1] for c in cen) and all(sd[1] for sd in seeds)
    res, okp = R.eval_prog(ly, KP, [R.cm_adde(c[0], r) for c, r in zip(cen, rad)], pins, [sd[0] for sd in seeds])
    outs = [R.node_at(res, k) for k in KO]
    return ok and okp and len(KO) == 4 and len(rad) == len(cenD), outs

def kill_choose(ly, dU, outs, order=(1, 4, 2, 5, 3)):

    A1, M5, L0, Nm = outs
    lM5, lL0, lNum = lo_best(ly, M5), lo_best(ly, L0), lo_best(ly, Nm)
    for t in order:
        k = (t, lM5, lL0, lNum)
        if kill_test(ly, dU, A1, M5, L0, Nm, k):
            return k
    return None

def lo_gt(ly, x, T):
    return lo_ok(ly, x, T + 1)

def disj_pair(ly, ci, cj, ri, rj):
    a, oka = R.cm_mk(ly, *ci)
    b, okb = R.cm_mk(ly, *cj)
    return oka and okb and lo_gt(ly, R.cm_sub(a, b), ri + rj)
