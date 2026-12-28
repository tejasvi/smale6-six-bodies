"""group2.py: group1 with squares of the s-plane s = z + (slot 0), linear in s, N5 / N3 as a ratio, and the data of a pair (mean, D, a) read off Q = NX / prod (X - s_i)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
from group1 import *          # Kit, mainXT, nodeN, nodeP, nodeW, nodeRow, pt_dist, locOK, tree_stat, F
import group1 as V1


def cellRad(h): return (1449 * h) // 1024 + 1


def cellDev(D, h): return (D[0], D[1], [cellRad(h)])


def tcb(k, D, f): return k.TK.tk_toCB(k.P, D, f)      # Lean TK.toCB (slots allowed)


def drop0(k, D, f): return k.TK.tk_dropTo(k.P, D, f, 0)   # slot part into the remainder: membership for S = []


# ------------------------------------------------------------------ numeric data (no claim)
def poly_at(k, f, X, Y):
    """value of the polynomial part of a Taylor model at real (X, Y), mp"""
    mp = k.mp; T = mp.mpf(2) ** k.P; s = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row[:d + 1]): s += mp.mpc(a[0] - a[1], a[2] - a[3]) / T * X ** (d - j) * Y ** j
    return s


def nx_num(k, x, t, z):
    """t^168 NX(z) numerically"""
    mp = k.mp; mu2 = -x * (1 + t ** 3) / (1 - x ** 3 * t ** 3); mu3h = (1 + x ** 3) / (1 - x ** 3 * t ** 3); A2 = -x * x
    v = mp.cbrt(mu3h - mu2 * A2 * z ** 3); w = mp.exp(2j * mp.pi / 3); r = mp.mpf(1)
    for vm in (v, w * v, w * w * v): r *= k.E.main_homog_val(A2, -1 / (t * t), mu2, t * t * mu3h, z, vm) * t ** 56
    return r


