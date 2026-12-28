import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
sys.path.insert(0, ROOT_ + '/program/roots')
import npamh_ra_dryrun_v3 as R
import json, numpy as np
from fractions import Fraction as Fr
N, CUR, CC = (200, [None], {})
base_check, base_solve = (R.check, R.solve)

def seed(slot, conv, tag, key, idx, cen):
    f = f'{R.M}/bulk/seeds/conv_{slot}_{CUR[0]}.json'
    if f not in R.SD:
        R.SD[f] = json.load(open(f))
    S = R.SD[f]
    s = next((x for x in S['seeds'] if x['key'] == key and int(x['idx']) == idx))
    a = [Fr(x) for x in S['target_wqt']]
    z = np.array([complex(float(x), float(y)) for x, y in s['zeta']])
    for i in range(1, N + 1):
        l = Fr(i, N)
        z, ok = R.kd(key).newton(np.array([float(x) for x in R.E1.fam_point(key, *[u + l * (v - u) for u, v in zip(a, cen['c'])])]), z, 40)
        if not ok:
            return None
    return [[repr(float(v.real)), repr(float(v.imag))] for v in z]

def check(job, box, full=False):
    first = 'M' if job['tag'] in ('past', 'bandN2') else 'P' if box[4] >= Fr(84, 100) else job['conv']
    best = None
    for c in [first] + [x for x in ('O', 'M', 'P') if x != first and (x != 'P' or box[4] >= Fr(80, 100))]:
        CUR[0] = c
        R.CACHE = CC.setdefault(c, {})
        if len(R.CACHE) > 200:
            R.CACHE.clear()
        ok, sc, info = base_check(job, box, full)
        info['start'] = f'{c}{N}'
        if ok:
            return (ok, sc, info)
        if best is None or sc < best[1]:
            best = (ok, sc, info)
    return best
R.seed, R.check = (seed, check)
