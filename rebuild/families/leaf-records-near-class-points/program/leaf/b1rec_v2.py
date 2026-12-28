import os
import sys
import json
import time
import argparse
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
import b1rec_v1 as B1
import tailclus_v4 as TC
import tailclus_b1_nest_v2 as NV
from tailclus_v4 import R, System, newton, PZ
from ptm_pp_gen_v1 import tube_check_models, krawczyk_radii, to_model as to_model_sparse
NAMED = ('py', 'n12', 'd12', 'n13', 'd13', 'n23', 'd23', 'xN', 'xD', 'yD')

def coefs_k(ly, P):
    u = ly.unpack(P)
    cs = [u[a] for a in ly.K]
    assert ly.pack(dict(zip(ly.K, cs))) == P, 'component is not canonical'
    while cs and cs[-1] == 0:
        cs.pop()
    return cs

def fit_and_check2(ly, sysm, z, n, pv_torus, pins, N, d, dY, rad0=None, maxit=12):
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
    Yall = [[to_model_sparse(ly, PZ.taylor3(Yv[..., i, j], N, dY)[0]) for j in range(n)] for i in range(n)]
    Ymods = [[y_[0] for y_ in row] for row in Yall]
    rad0 = rad0 or [1 << ly.SC - 40] * n
    ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Ymods, pins, rad0, maxit=maxit)
    return dict(ok=bool(ok), rad=[int(v) for v in rad], its=its, tails=tails, cenD=cenD, cos=cos, cv=cv, cond=cond, YD=[[y_[1] for y_ in row] for row in Yall], maxBrow=max((sum(Bm[i]) / ly.ONE for i in range(n))), rho=[int(v) for v in rho])

def frac(x):
    return [int(x.numerator), int(x.denominator)]

def instance_data(cs, wc, pvc, ONE):
    r0, r1, r2, r3 = wc[0:4]
    roots = np.roots([1, -r3, -r2, -r1, -r0])
    out = []
    for t in roots:
        fins = [t] + [sum((wc[4 + 4 * j + k] * t ** k for k in range(4))) for j in range(B1.NU - 1)]
        v = B1.np_eval(cs['prog'], fins, [complex(p[0]) for p in pvc], ONE)
        out.append(dict(t=[t.real, t.imag], U2=[(fins[1] ** 2).real, (fins[1] ** 2).imag], abs={k: abs(v[cs[k]]) for k in NAMED}, rows=max((abs(v[r]) for r in cs['rows']))))
    U2 = [complex(*o['U2']) for o in out]
    order = sorted(range(4), key=lambda i: (round(U2[i].real, 9), round(U2[i].imag, 9)))
    groups = [order[0:2], order[2:4]]
    spread = max((abs(U2[g[0]] - U2[g[1]]) for g in groups))
    gap = abs(U2[groups[0][0]] - U2[groups[1][0]])
    return dict(roots=out, groups=groups, U2_within_group=spread, U2_between_groups=gap, min_abs_t=min((abs(complex(*o['t'])) for o in out)), min_units=min((min((o['abs'][k] for k in ('xN', 'xD', 'py', 'yD', 'd12', 'd13', 'd23'))) for o in out)))
