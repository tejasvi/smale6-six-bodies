#!/usr/bin/env python3

import cmath
import gzip
import json
import math
import os
import sys
import numpy as np
i, j, acr, aci, r, pre = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
Q = 2 ** 30
M1Q, M2Q, HQ = 450971566 + i * 10737418, 268435456 + j * 10737418, 5368709
M1, M2 = M1Q / Q, M2Q / Q
M3 = 1 - M1 - M2
ac = complex(acr, aci)
if '--dbl' in sys.argv:
    w = cmath.exp(2j * math.pi / 3 * int(sys.argv[sys.argv.index('--dbl') + 1]))
    ac = -(M2 + M3 * w) / M1
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'starts_near_one.py')).read()
g = {'np': np, 'm1': M1, 'm2': M2, 'm3': M3}
exec(compile(src, 'starts', 'exec'), g)
e = 9e-4 * cmath.exp(0.3j if ac.imag >= 0 else -0.3j)
gr, v = g['starts'](e)
v, st = g['newton'](v, e, 40)
assert (st < 1e-8).all(), st.max()
gr, v = g['reps'](gr, v)
assert len(v) == 120, len(v)

def go(v, e0, e1):

    t, dt = 0.0, 2e-3
    while t < 1:
        t2 = min(1.0, t + dt)
        w, st = g['newton'](v, e0 + (e1 - e0) * t2, 6)
        mv = np.max(np.abs(w - v) / (np.abs(v) + 1e-300))
        if (st < 1e-9).all() and mv < 0.15:
            v, t, dt = w, t2, min(0.02, dt * 1.3)
        else:
            dt /= 2
            if dt < 1e-7:
                return None, t
    return v, 1.0

e1 = ac - 1
for bend in (0.0, 0.15, -0.15, 0.3, -0.3):
    mid = (e + e1) / 2 + 1j * bend * (e1 - e)
    w, t = go(v, e, mid)
    if w is not None:
        w, t = go(w, mid, e1)
    if w is not None:
        break
    print('path with bend %.2f stuck at %.5f' % (bend, t))
assert w is not None
gr, v = g['reps'](gr, w)
assert len(v) == 120, 'classes at the centre: %d' % len(v)
e = e1
x, y, p, q, c = v.T
G = np.stack([p / x, q / y, c / (x * y)], 0)[None]
np.savez(pre + '_states.npz', t=np.array([0.5]), a=np.array([1 + e]), x=x[None], y=y[None], g=G)
rec = dict(format='PRODDISC_v1', box=dict(id='%+03d%+03d' % (i, j), m1q=M1Q, m2q=M2Q, hq=HQ), root=0, disc=0, ext=False, labels=list(range(120)), ac=[ac.real, ac.imag],
           acq=[int(round(ac.real * Q)), int(round(ac.imag * Q))], r=r, tnear=0.5, third=0, end=[], nod2=[], layout=dict(n=3, d1=6, d2=8, SC=60, s=184, N=20),
           centre=dict(t_near=0.5, d_near=0.0, ok=True), tiles_src=dict(file='old_tile_v2', k=0, code='', n_tiles=1, rscale=1.0))
with gzip.open(pre + '_rec.json.gz', 'wt') as f:
    json.dump(rec, f)
b = -M3 * ac / (M1 * ac + M2)
print('box %+d%+d masses %.6f %.6f %.6f centre a = %.6f%+.6fi |a| %.6f, b = %.6f%+.6fi |b| %.6f, r %.4f; states at a = %.5f%+.5fi, 120 classes' % (
    i, j, M1, M2, M3, ac.real, ac.imag, abs(ac), b.real, b.imag, abs(b), r, (1 + e).real, (1 + e).imag))
