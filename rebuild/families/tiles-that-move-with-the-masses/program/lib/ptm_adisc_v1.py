import os
import sys
import math
import numpy as np
S = ''
PTM = S + '/d3lean/ptm'
HAND = S + ''
sys.path.insert(0, PTM)
sys.path.insert(1, HAND)
import ptm_ref_v1 as R
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton

def torus3(N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    T0, T1, T2 = np.meshgrid(w, w, w, indexing='ij')
    return (T0.ravel(), T1.ravel(), T2.ravel())

def taylor3(vals, N, d):
    V = np.asarray(vals).reshape(np.shape(vals)[:-1] + (N, N, N))
    C = np.fft.fftn(V, axes=(-3, -2, -1)) / N ** 3
    out = {}
    tail = 0.0
    for a0 in range(N // 2):
        for a1 in range(N // 2):
            for a2 in range(N // 2):
                if a0 + a1 + a2 <= d:
                    out[a0, a1, a2] = C[..., a0, a1, a2]
                else:
                    tail = tail + np.abs(C[..., a0, a1, a2])
    return (out, tail)

def peval3(co, t0, t1, t2):
    return sum((c * t0 ** a[0] * t1 ** a[1] * t2 ** a[2] for a, c in co.items()))
G = {}

def track(c, radii, msteps=21, asteps=40, iters=3, sysm=None):
    sysm = sysm or system_for(c['chart'])
    shp = G['T'][0].shape
    z = [np.full(shp, v, dtype=complex) for v in c['z0']]
    bad = False
    for sv in np.linspace(0, 1, msteps):
        z, err = newton(sysm, z, base(sv, 0.0), iters=iters)
        if not np.all(np.isfinite(err)) or err > 1e-07:
            bad = True
    out = {}
    fr = sorted(radii)
    grid = np.linspace(0, 1, asteps + 1)
    for s0, sa in zip(grid[:-1], grid[1:]):
        z, ok = _astep(sysm, z, s0, sa, G.get('adapt', 0), iters)
        if not ok:
            bad = True
        for f in fr:
            if abs(sa - f) < 1e-12:
                z2, err2 = newton(sysm, z, base(1.0, sa), iters=2)
                out[f] = ([v.copy() for v in z2], bad or not (np.all(np.isfinite(err2)) and err2 < 1e-09))
    return out
