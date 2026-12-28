import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import cmath
import json
import math
import sys
import time
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/roots')
import npamh_rc_dryrun_v2 as DR
sys.path.insert(0, ROOT_ + '/program/double')
import npmp_ce_v1 as M
import npmp_core_v1 as C4n
import npmp_pair_gen_v1 as G2
EBU = DR.EBU
SC = 2 ** 80
MH = ROOT_ + '/data/start'
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
KORDER = ['T3rep', 'T3rem', 'T2p', 'T2m', 'TKp', 'TKm', 'T3ab', 'S']

def tup(e):
    return G2.to_tuple(e)

def lst(e):
    return G2.to_list(e)
ROWS7 = {k: [tup(r) for r in DR.TR['kinds'][k]['rows']] for k in ('PNb', 'PNeP', 'PNeM')}
KILLS = {k: [tup(DR.TR['kinds'][k]['kills'][kid]) for kid in MENU8] for k in ('PNb', 'PNeP', 'PNeM')}

def lift_rows(R7):
    out = [R7[0], R7[1]]
    for i in range(2, 7):
        c0, c1 = M.liftP(3, 2, 6, R7[i])
        out += [c0, c1]
    return out
ROWS12 = lift_rows(ROWS7['PNb'])
KL = EBU.G.Kind({'rows': [lst(r) for r in ROWS12], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 12, {})
KP = {'PNb': DR.KP_PNB, 'PNeP': DR.KP_PNEP, 'PNeM': EBU.G.Kind({'rows': DR.TR['kinds']['PNeM']['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})}
SEEDF = {'N1': 'conv_N1_M.json', 'N2': 'conv_N2_I.json'}

def load_seeds(slot):
    S = json.load(open(MH + '/bulk/seeds/' + SEEDF[slot]))
    tw = tuple((float(Fr(x)) for x in S['target_wqt']))
    return (tw, {(s['key'], int(s['idx'])): np.array([complex(float(a), float(b)) for a, b in s['zeta']]) for s in S['seeds']})

def track_straight(K, key, z0, start, target, n=400):
    z = z0.copy()
    for s in range(1, n + 1):
        x = [start[i] + (target[i] - start[i]) * s / n for i in range(3)]
        z, ok = K.newton(EBU.par_of(key, *x), z, 60)
        if not ok:
            return None
    return z

def lift_from_double(zf, v):
    xi = zf[6]
    Bv = [v[j] / v[6] for j in range(2, 6)]
    A = [zf[0], zf[1]] + [zf[j] - Bv[j - 2] * xi for j in range(2, 6)]
    return np.array(A + [xi * xi] + Bv + [-2 * xi], dtype=complex)

def members(L):
    A = list(L[:6])
    F0, F1 = (L[6], L[11])
    Bv = [0, 0] + list(L[7:11])
    d = cmath.sqrt(F1 * F1 / 4 - F0)
    out = []
    for xi in (-F1 / 2 + d, -F1 / 2 - d):
        out.append(np.array([A[j] + Bv[j] * xi for j in range(6)] + [xi]))
    return out
