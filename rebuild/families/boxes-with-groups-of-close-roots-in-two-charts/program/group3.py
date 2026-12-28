"""group3.py: the checks TTRFar1.CL2.OpsV2: factors of degree 2 (pair, two=True) and 1 (single root), squares with one dominant term (big12, big13, big23)."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__))
from group2 import *
import group1 as V1
import group2 as V2
from boxes import abs, sum


def mulAll(k, D, l, acc):
    for f in l: acc = k.TK.tk_mul(k.P, k.K, D, acc, f)
    return acc


def bigOK(k, D, a, b, p, T):
    from tra1_mirror import cb_up, cb_lo2
    s = cb_up(tcb(k, D, a)) + cb_up(tcb(k, D, b)); t = cb_up(tcb(k, D, T)); return s * s * (t * (t * t)) < (cb_lo2(tcb(k, D, p)) << (3 * k.P))


def tree_stat(t, st=None):
    return V1.tree_stat(t, st)


def choose_nodes(k, facs, cls, rad):
    """deg + 1 nodes: on circles of radius rad round the centres, away from the certified roots and from each other (no claim)"""
    mp = k.mp; T = mp.mpf(2) ** k.P; val = lambda p: complex(mp.mpc(p[0] - p[1], p[2] - p[3]) / T); ss = [val(k.TK.cen(c["sC"])) for c in cls]; cc = [val(f["g"]) for f in facs]; out = []; rad = float(rad)
    import cmath
    for n, f in enumerate(facs):
        need = (2 if f["two"] else 1) + (1 if n == 0 else 0); cand = []
        for r in (rad, 0.7 * rad, 1.4 * rad):
            for j in range(24):
                z = cc[n] + r * cmath.exp(2j * cmath.pi * j / 24); d = min([abs(z - s) for s in ss] + [2.0] + [abs(z - c) for i, c in enumerate(cc) if i != n]); cand.append((min(d, 1.0), z))
        got = []; sep = 1.2
        while len(got) < need and sep > 0.2:
            got = []
            for d, z in sorted(cand, key=lambda q: -q[0]):
                if all(abs(z - w) > sep * rad for w in got) and all(abs(z - w) > 0.3 * rad for w in out): got.append(z)
                if len(got) == need: break
            sep *= 0.8
        out += got
    return [k.G.ptc(mp.mpc(z.real, z.imag)) for z in out]


def scale_consts(k, a0):
    """constants with product about 1 / |a0|: exact powers 2^-100 and one rest factor; returns (list of Taylor models, exact product as mp)"""
    mp = k.mp; T = mp.mpf(2) ** k.P; l = []; v = mp.mpf(1); a = abs(a0)
    while a * v > mp.mpf(2) ** 100: l.append(k.TK.tk_ofPt((1 << (k.P - 100), 0, 0, 0))); v *= mp.mpf(2) ** -100
    r = k.G.fx(1 / (a * v)); l.append(k.TK.tk_ofPt((r, 0, 0, 0))); return l, v * mp.mpf(r) / T
