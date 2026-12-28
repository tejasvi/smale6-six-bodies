import os
import sys
import json
import time
import argparse
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
import tailclus_v4 as TC
from tailclus_v4 import R, System, newton, PZ, dyad, masses, zeta_of, B2_point
W3 = TC.W3

def base_nodes_scaled(Bd):
    s, A, Tau = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    half = Bd.cst(Bd.ONE // 2, 0)
    one = Bd.one()
    m1 = Bd.mul(s, s)
    h = Bd.mul(m1, A)
    T = Bd.sub(one, Bd.mul(m1, Tau))
    om = Bd.sub(one, m1)
    m2 = Bd.mul(Bd.mul(om, Bd.add(one, h)), half)
    m3 = Bd.mul(Bd.mul(om, Bd.sub(one, h)), half)
    Tp = Bd.add(T, Bd.cst(0, Bd.ONE))
    Tm = Bd.sub(T, Bd.cst(0, Bd.ONE))
    return (m1, m2, m3, Tp, Tm)
TC.base_nodes = base_nodes_scaled

def zeta_sc(s, A, Tau):
    m1 = s * s
    return zeta_of(s, m1 * A, 1 - m1 * Tau)
