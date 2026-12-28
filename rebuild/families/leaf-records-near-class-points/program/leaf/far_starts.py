import json

import numpy as np

import s0_epilot_v1 as EPI
import s0_epilot_v3 as B3
import start_values

NB, System = B3.NB, B3.System
plain = B3.cont_seeds
SYS = {}
EP = {}


def solve(sy, z, pv, it):
    return NB.V3.newton(sy, [np.array([t]) for t in z], pv, iters=it)


def fin(z):
    return all(np.isfinite(complex(t).real) and np.isfinite(complex(t).imag) for t in z)


def distinct(c):
    """smallest distance of two of the solutions, relative to the size of each coordinate"""
    if not all(fin(z) for z in c):
        return 0.0
    sc = [max(max(abs(z[j]) for z in c), 1e-12) for j in range(5)]
    return min(max(abs(a[j] - b[j]) / sc[j] for j in range(5)) for i, a in enumerate(c) for b in c[:i])


def systems(ly, WT):
    if ly.ONE not in SYS:
        SYS[ly.ONE] = (System(ly.ONE, 8, EPI.root_fn(WT, [0] * 8, [0] * 8)), System(ly.ONE, 5, EPI.class_fn([0] * 8, [0] * 5, [0] * 5)))
    return SYS[ly.ONE]


def step(rs, cs, w, c, pv, it=6):
    zz, _ = solve(rs, w, pv, it)
    w = [complex(t[0]) for t in zz]
    q = pv + [np.array([t]) for t in w]
    out = []
    for z in c:
        zz, _ = solve(cs, z, q, it)
        out.append([complex(t[0]) for t in zz])
    return w, out


def cont_seeds(ly, M, WT, rseed, cseeds, ec, Dl, Ac, K):
    """start values carried along from mass zero; where two of the five run into the same solution they are taken at a point further away and carried along the straight way back"""
    w, c = plain(ly, M, WT, rseed, cseeds, ec, Dl, Ac, K)
    if distinct(c) > 1e-5:
        return w, c
    rs, cs = systems(ly, WT)
    A = np.array([complex(Ac)])
    for rad in (2.0, 4.0, 7.0, 11.0):
        for k in range(8):
            P = Dl + rad * start_values.eighth(k + 0.5 * (rad == 4.0))
            r0, c0 = EPI.limit_seed(EP['point'], P)
            v, q = [complex(t) for t in r0], [[complex(t) for t in z] for z in c0]
            try:
                for i in range(1, 9):
                    v, q = step(rs, cs, v, q, [np.array([complex(ec * i / 8)]), np.array([P]), A], 8)
                if not (fin(v) and distinct(q) > 1e-3):
                    continue
                n = int(6 * rad)
                for i in range(1, n + 1):
                    v, q = step(rs, cs, v, q, [np.array([complex(ec)]), np.array([P + (Dl - P) * i / n]), A])
            except (np.linalg.LinAlgError, FloatingPointError, OverflowError, ValueError):
                continue
            if fin(v) and distinct(q) > 1e-5 and max(abs(a - b) for a, b in zip(v, w)) < 1e-6:
                return v, q
    return w, c


def use(path):
    with open(path) as f:
        EP['point'] = json.load(f)
    B3.cont_seeds = cont_seeds
