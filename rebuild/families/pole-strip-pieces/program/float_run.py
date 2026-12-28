"""Float image of the straight-line program and of its half plane tests."""
import sys, cmath, math, json, time
sys.dont_write_bytecode = True
import numpy as np, float_scale as C
from float_polys import Alg, M, l1
import fixed_order as FX
T0 = 99 / 2 ** 19
D, DX = (6, 4)

def run(A, ins, env, stop=None):
    r = []
    for t in ins[:stop]:
        o = t[0]
        if o == 'var':
            v = env[t[1]]
        elif o == 'cst':
            v = A.of(complex(t[1], t[2]))
        elif o == 'kmul':
            v = r[t[1]] * complex(t[2], t[3])
        elif o == 'neg':
            v = -r[t[1]]
        elif o == 'inv':
            v = r[t[1]].inv('r%d' % t[1])
        else:
            a, b = (r[t[1]], r[t[2]])
            v = a + b if o == 'add' else a - b if o == 'sub' else a * b
        r.append(v)
    return r

def tests(A, q):
    z, w = (q['mu54'] * q['Ax'], q['M14'] * q['Bu'])
    p = z * w
    n = p.c[0, 0]
    v = M(A, p.c / n, 0.0)
    y = A.of(1.0)
    for _ in range(6):
        y = M(A, (y * (3.0 - v * y * y) * 0.5).c, 0.0)
    h = FX.root(1 / n)
    h = h if (h * z.c0()).real > 0 else -h
    g = M(A, FX.times(y.c, h), 0.0)
    s = []
    for r in (z, q['mu54'] * q['Kx'], w):
        u = g * r
        k = C.rscale(A, u)
        s.append(M(A, k.c / FX.length(u.c0()), 0.0))
    return (g, s)
