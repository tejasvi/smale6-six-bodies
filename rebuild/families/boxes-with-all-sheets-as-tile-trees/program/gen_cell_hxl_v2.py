from fractions import Fraction as Fr
import gen_cell_hxl_v1 as V1
import cmath
from hpure_track_lib_v1 import complete_368
import json
import numpy as np
from hpure_track_lib_v1 import track_detour
DETOURS = [(0.29, 0.17, 240), (-0.29, -0.17, 240), (0.37, -0.23, 320), (-0.37, 0.23, 320), (0.45, 0.3, 480), (-0.45, -0.3, 480), (0.15, 0.4, 400), (-0.15, -0.4, 400), (0.6, 0.1, 600), (-0.6, -0.1, 600)]
def _kite8(xm2, xm3):
    out = []
    for s02 in (1, -1):
        for s03 in (1, -1):
            for s23 in (1, -1):
                out.append(np.array([-xm2, -xm3, s02 * cmath.sqrt(4 / (1 + xm2 ** 2)), s02 * cmath.sqrt(4 / (1 + xm2 ** 2)), s03 * cmath.sqrt(4 / (1 + xm3 ** 2)), s03 * cmath.sqrt(4 / (1 + xm3 ** 2)), s23 * 2 / abs(xm2 - xm3)], dtype=np.complex128))
    return out
def get_cell_368_roots(a2, b2, a3, b3):
    try:
        return V1.get_cell_368_roots(a2, b2, a3, b3)
    except RuntimeError:
        pass
    xm2, xm3 = (float((a2 + b2) / 2), float((a3 + b3) / 2))
    seeds, meta = V1.load_seeds()

    def ctr(m):
        return (float(Fr(m['center'][0])), float(Fr(m['center'][1])))
    cands = sorted(meta, key=lambda m: abs(ctr(m)[0] - 0.375) + abs(ctr(m)[1] - xm3))[:3]
    cands += sorted(meta, key=lambda m: abs(ctr(m)[0] - xm2) + abs(ctr(m)[1] - xm3))[:2]
    best = 0
    for bm in cands:
        R0 = seeds[f"c{bm['cid']}"].astype(np.complex128)
        cx, cy = ctr(bm)
        for e2, e3, st in DETOURS:
            Rctr, _ = track_detour(cx, cy, R0, xm2, xm3, steps=st, e2=e2, e3=e3)
            R = complete_368(xm2, xm3, Rctr)
            best = max(best, len(R))
            if len(R) == 368:
                return R
    fibs = [json.loads(l) for l in open(V1.FIBRES_LOW)]
    fibs.sort(key=lambda d: abs(d['x2'] - xm2) + abs(d['x3'] - xm3))
    for f in fibs[:3]:
        src = np.array([[complex(r[k][0], r[k][1]) for k in [5, 6, 0, 1, 2, 3, 4]] for r in f['u']], dtype=np.complex128)
        for e2, e3, st in DETOURS:
            Rctr, _ = track_detour(float(f['x2']), float(f['x3']), src, xm2, xm3, steps=st, e2=e2, e3=e3)
            R = complete_368(xm2, xm3, np.array(list(Rctr) + _kite8(xm2, xm3), dtype=np.complex128))
            best = max(best, len(R))
            if len(R) == 368:
                return R
    raise RuntimeError(f'v2: could not obtain 368 roots at ({xm2}, {xm3}); best {best}')
