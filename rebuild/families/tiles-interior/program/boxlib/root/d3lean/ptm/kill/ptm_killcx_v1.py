#!/usr/bin/env python3

import sys

S = 'BOXLIB'
sys.path.insert(0, S + '/d3lean/ptm')
sys.path.insert(1, S + '/d3np_end/adisc')
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
from ptm_adisc_v1 import im_gt_c

def q_of(ly, L0, Nm, sd):

    r, okr = R.cm_rcp(ly, L0, sd)
    q, okq = R.cm_mul(ly, Nm, r)
    return q, okr and okq

def kill_test_c(ly, dU, A1, M5, L0, Nm, sd, k):
    test, lM5, lL0, lNum = k
    if test == 1:
        return KL.lo_ok(ly, A1, 1) and im_gt_c(ly, M5, 0)
    if test == 2:
        return KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, M5, lM5) and dU <= 9 * lM5
    if test == 3:
        q, okq = q_of(ly, L0, Nm, sd)
        return KL.lo_ok(ly, L0, 1) and okq and im_gt_c(ly, q, 0)
    if test == 4:
        return Nm[2] < ly.HALF and KL.lo_ok(ly, L0, lL0) and KL.hiv(ly, Nm) < 9 * lL0
    if test == 5:
        return (KL.lo_ok(ly, A1, 1) and 0 < lL0 and KL.lo_ok(ly, L0, lL0) and KL.lo_ok(ly, M5, lM5)
                and KL.lo_ok(ly, Nm, lNum) and dU * KL.hiv(ly, L0) <= lM5 * lNum)
    return False

def kill_check_c(ly, dU, KP, KO, cenD, rad, pins, seedD, qs, k):
    cen = [R.cm_mk(ly, *p) for p in cenD]
    seeds = [R.cm_mk(ly, *p) for p in seedD]
    ok = all(c[1] for c in cen) and all(sd[1] for sd in seeds)
    n = min(len(cen), len(rad))
    res, okp = R.eval_prog(ly, KP, [R.cm_adde(c[0], r) for c, r in zip(cen[:n], rad[:n])], pins, [sd[0] for sd in seeds])
    if not (len(KO) == 4 and len(rad) == len(cenD) and ok and okp):
        return False
    A1, M5, L0, Nm = [R.node_at(res, kk) for kk in KO]
    sd = seeds[qs][0] if qs < len(seeds) else (0, 0, 0, 0)
    return kill_test_c(ly, dU, A1, M5, L0, Nm, sd, k)

def kill_choose_c(ly, dU, outs, sd, order=(1, 4, 2, 5, 3)):

    A1, M5, L0, Nm = outs
    lM5, lL0, lNum = KL.lo_best(ly, M5), KL.lo_best(ly, L0), KL.lo_best(ly, Nm)
    for t in order:
        k = (t, lM5, lL0, lNum)
        if kill_test_c(ly, dU, A1, M5, L0, Nm, sd, k):
            return k
    return None
