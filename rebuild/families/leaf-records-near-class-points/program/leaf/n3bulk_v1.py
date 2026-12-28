import os
import sys
import json
import gzip
import time
import math
import hashlib
import argparse
from fractions import Fraction as Fr
import numpy as np
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
import pairtube_n3_v2 as PT
import tailclus_v5 as V5
import tailclus_v4 as TC
from tailclus_v4 import R, System, newton, PZ
from ptm_pp_gen_v1 import tube_check_models
sys.set_int_max_str_digits(0)

def digits(ly, P):
    u = ly.unpack(P)
    return [int(u[k]) for k in ly.K]

def fit_and_check_y(ly, sysm, z, n, pv_torus, pins, N, d, dY, maxit=12):
    from ptm_pp_gen_v1 import krawczyk_radii
    T = PZ.torus3(N)
    cos, tails = ([], [])
    for k in range(n):
        co, tail = PZ.taylor3(z[k], N, d)
        cos.append(co)
        tails.append(float(tail))
    cenD = [PZ.to_model(ly, co)[1] for co in cos]
    cv = [PZ.peval3(co, *T) for co in cos]
    Jv = sysm.Jnum(cv, pv_torus)
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T[0].shape) for j in range(n)], -1) for i in range(n)], -2)
    cond = float(np.max(np.linalg.cond(Jm)))
    Yv = np.linalg.inv(Jm)
    YD, Ym = ([], [])
    for i in range(n):
        rowD, rowM = ([], [])
        for j in range(n):
            co = PZ.taylor3(Yv[..., i, j], N, dY)[0]
            re_ = {a: int(round(float(np.real(co[a])) * ly.ONE)) if a in co else 0 for a in ly.K}
            im_ = {a: int(round(float(np.imag(co[a])) * ly.ONE)) if a in co else 0 for a in ly.K}
            m, ok = R.cm_mk(ly, ly.pack(re_), ly.pack(im_))
            assert ok, 'Y layout'
            rowD.append((ly.pack(re_), ly.pack(im_)))
            rowM.append(m)
        YD.append(rowD)
        Ym.append(rowM)
    ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Ym, pins, [1 << ly.SC - 40] * n, maxit=maxit)
    return dict(ok=bool(ok), rad=[int(v) for v in rad], its=its, tails=tails, cenD=cenD, cos=cos, cv=cv, cond=cond, YD=YD, maxBrow=max((sum(Bm[i]) / ly.ONE for i in range(n))), rho=[int(v) for v in rho])

def models_from(ly, cen_l, Y_l):
    cenR = [(ly.pack(dict(zip(ly.K, c['re']))), ly.pack(dict(zip(ly.K, c['im'])))) for c in cen_l]
    YR = [[R.cm_mk(ly, ly.pack(dict(zip(ly.K, y['re']))), ly.pack(dict(zip(ly.K, y['im']))))[0] for y in row] for row in Y_l]
    return (cenR, YR)

def lo_diff(a, b, e):
    ra, ia = a
    rb, ib = b
    c0 = max(abs(ra[0] - rb[0]), abs(ia[0] - ib[0]))
    s = sum((abs(x - y) for x, y in zip(ra[1:], rb[1:]))) + sum((abs(x - y) for x, y in zip(ia[1:], ib[1:])))
    return c0 - s - e

def disj(classes, kmax):

    def unscaled(cl, j):
        sh = cl['cexp'][j] + kmax
        re, im = cl['cen'][j]
        return ([v << sh for v in re], [v << sh for v in im], cl['rad'][j] << sh)
    n = len(classes)
    U = [[unscaled(cl, j) for j in range(5)] for cl in classes]
    wit, unres = ([], [])
    for i in range(n):
        for k in range(i + 1, n):
            w = -1
            for j in range(5):
                ri, ii, rdi = U[i][j]
                rk, ik, rdk = U[k][j]
                if lo_diff((ri, ii), (rk, ik), 0) > rdi + rdk:
                    w = j
                    break
            wit.append(w)
            if w < 0:
                unres.append([classes[i]['c'], classes[k]['c']])
    return (wit, unres)
