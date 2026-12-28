import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import os
import json
import time
import math
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(100000)
sys.path.insert(0, ROOT_ + '/program/roots')
import numpy as np
import npamh_ra_dryrun_v4 as R4
R = R4.R
sys.path.insert(0, ROOT_ + '/program/pairs')
import nr_pair_pilot_v3 as PL
E5 = R.E5
G2, M, C4n, DR = (PL.G2, PL.M, PL.C4n, PL.DR)

def make_lift(slot, pair, fp):
    b, ke, e = pair
    start, seeds = PL.load_seeds(slot)
    if ('PNb', b) not in seeds:
        return None
    zb = PL.track_straight(PL.KP['PNb'], 'PNb', seeds['PNb', b], start, fp)
    if zb is None:
        return None
    _, J, _ = PL.KP['PNb'].jac(PL.EBU.par_of('PNb', *fp), zb)
    _, _, Vh = np.linalg.svd(J)
    v = Vh[-1].conj()
    if abs(v[6]) < 1e-12:
        return None
    L0 = PL.lift_from_double(zb, v)
    L, ok = PL.KL.newton(PL.EBU.par_of('PNb', *fp), L0, 80)
    if not ok:
        return None
    return L

def lift_to(Lfp, fp, ctr):
    L = np.array(Lfp, dtype=complex)
    for s in range(1, 41):
        xx = [fp[i] + (ctr[i] - fp[i]) * s / 40 for i in range(3)]
        L, ok = PL.KL.newton(PL.EBU.par_of('PNb', *xx), L, 60)
        if not ok:
            return None
    return L

def split(box, ax):
    a = 'wqt'.index(ax)
    lo, hi = (box[2 * a], box[2 * a + 1])
    m = (lo + hi) / 2
    b1, b2 = (list(box), list(box))
    b1[2 * a + 1] = m
    b2[2 * a] = m
    return (tuple(b1), tuple(b2))
