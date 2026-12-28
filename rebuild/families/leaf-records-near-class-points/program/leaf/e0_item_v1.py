import os
import sys
import json
import gzip
import time
import math
import argparse
import traceback
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

def frs(v):
    return [Fr(x) for x in v.split(',')]
SQ3_LO, SQ3_HI = (Fr(17320508075688772935, 10 ** 19), Fr(17320508075688772936, 10 ** 19))

def pE_box(pt):
    import e0_lib_v1 as L
    L.mp.mp.dps = 40
    P = L.point(pt)
    re_, im_ = (P['pE'].real, P['pE'].imag)
    q = 10 ** 30
    return ((Fr(int(L.mp.floor(re_ * q)), q), Fr(int(L.mp.ceil(re_ * q)), q)), (Fr(int(L.mp.floor(im_ * q)), q), Fr(int(L.mp.ceil(im_ * q)), q)))

def corners(lf):
    x0, x1, y0, y1 = lf['sq']
    e0, e1 = lf['eps']
    return [(e * e * x, e * e * y) for e in (e0, e1) for x in (x0, x1) for y in (y0, y1)]

def meets_B2(pt, lf):
    if pt != 2:
        return False
    import cmath
    (pr0, pr1), (pi0, pi1) = pE_box(pt)
    pE = complex(float(pr0), float(pi0))
    pB2 = complex(1.5, 1.5 * 3 ** 0.5)
    x0, x1, y0, y1 = (float(v) for v in lf['sq'])
    e0, e1 = (float(v) for v in lf['eps'])
    for i in range(9):
        for j in range(9):
            for e in (e0, (e0 + e1) / 2, e1):
                D = complex(x0 + (x1 - x0) * i / 8, y0 + (y1 - y0) * j / 8)
                if abs(pE + e * e * D - pB2) <= 0.25 + 1 / 64:
                    return True
    return False

def outside_zone(lf, rout):
    x0, x1, y0, y1 = lf['sq']
    e0 = lf['eps'][0]
    nx = Fr(0) if x0 <= 0 <= x1 else min(abs(x0), abs(x1))
    ny = Fr(0) if y0 <= 0 <= y1 else min(abs(y0), abs(y1))
    return e0 ** 4 * (nx * nx + ny * ny) > rout * rout

def leaf_pins_B(lf, row):
    x0, x1, y0, y1 = lf['sq']
    h = x1 - x0
    if lf.get('pc') is not None:
        (cx, cy), r = lf['pc']
        return dict(eps='%s,%s' % tuple(lf['eps']), Dc='%s,%s' % (cx, cy), Dr=str(r), Ac=row['Ac'], rA=row['rA'])
    return dict(eps='%s,%s' % tuple(lf['eps']), Dc='%s,%s' % ((x0 + x1) / 2, (y0 + y1) / 2), Dr=str(3 * h / 4), Ac=row['Ac'], rA=row['rA'])

def track_pts(tr):
    return [(0.0, tr['Delta0'])] + [(p['eps'], p['Delta']) for p in tr['track']]

def fold_centre(tracks, lf, key):
    em = (float(lf['eps'][0]) + float(lf['eps'][1])) / 2
    tr = [t for t in tracks if (t['cluster'], t['fold']) == key][0]
    D = min(track_pts(tr), key=lambda q: abs(q[0] - em))[1]
    cx, cy = (Fr(round(D[0] * 64), 64), Fr(round(D[1] * 64), 64))
    x0, x1, y0, y1 = lf['sq']
    r2 = max(((x - cx) ** 2 + (y - cy) ** 2 for x in (x0, x1) for y in (y0, y1)))
    r = Fr(int(math.isqrt(int(r2 * 4096))) + 1, 64)
    while (r - Fr(1, 64)) ** 2 >= r2 and r > Fr(1, 64):
        r -= Fr(1, 64)
    assert r * r >= r2
    return ((cx, cy), r)

def fold_info(tracks, lf):
    lo, hi = (float(lf['eps'][0]), float(lf['eps'][1]))
    x0, x1, y0, y1 = (float(v) for v in lf['sq'])
    cx, cy = ((x0 + x1) / 2, (y0 + y1) / 2)
    best = None
    for tr in tracks:
        sel = [D for e, D in track_pts(tr) if lo - 1 / 256 <= e <= hi + 1 / 256]
        if not sel:
            continue
        dist = min((((D[0] - cx) ** 2 + (D[1] - cy) ** 2) ** 0.5 for D in sel))
        spread = max((((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) ** 0.5 for a in sel for b in sel))
        if best is None or dist < best[1]:
            best = ((tr['cluster'], tr['fold']), dist, spread)
    return best

class NS:

    def __init__(self, **kw):
        self.__dict__.update(kw)

def run_leaf(lf, row, EM):
    p = leaf_pins_B(lf, row)
    pt = row['pt']
    if lf['mode'] == 'pair':
        cl = lf['fold'][0]
        rec = EM['LP'].run(NS(pt=pt, cluster=cl, off=0.8, d=6, N=16, **p))
        sm = rec.get('summary', {})
        if not (sm.get('pair_ok') and sm.get('singles_ok') == 18 and (sm.get('disj_unresolved') == 0)):
            return (False, rec, None, 'pair %s singles %s/18 disj unresolved %s' % (sm.get('pair_ok'), sm.get('singles_ok'), sm.get('disj_unresolved')))
        kill = EM['LP'].kill(rec)
        ok = kill['pair']['kill'] is not None and kill['summary']['singles_killed'] == 18
        return (ok, rec, kill, '' if ok else 'pair kill %s, single kills %d/18' % (kill['pair']['kill'], kill['summary']['singles_killed']))
    rec = EM['LB'].run(NS(pt=pt, d=6, N=16, dY=2, dYr=2, dY_fb=6, **p))
    sm = rec.get('summary', {})
    if not (sm.get('npass') == 20 and sm.get('disj_unresolved') == 0 and sm.get('cross_ok')):
        return (False, rec, None, 'tubes %s/20, disj unresolved %s, cross %s, root %s' % (sm.get('npass'), sm.get('disj_unresolved'), sm.get('cross_ok'), sm.get('why', 'ok')))
    kill = EM['LB'].kill(rec)
    ok = kill['summary']['killed'] == 20
    return (ok, rec, kill, '' if ok else 'kills %d/20' % kill['summary']['killed'])

def wjson(path, obj, gz=False):
    tmp = path + '.tmp'
    if gz:
        with gzip.open(tmp, 'wt') as f:
            json.dump(obj, f)
    else:
        with open(tmp, 'w') as f:
            json.dump(obj, f)
    os.replace(tmp, path)
