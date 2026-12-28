"""A real polynomial close to one over the size of a complex one."""
import sys, cmath, math
sys.dont_write_bytecode = True
import numpy as np
from float_polys import Alg, M, l1
T0 = 99 / 2 ** 19

def rscale(A, z):
    v = z.c[0] / z.c[0, 0]
    w = A.of(1.0)
    y = M(A, v[None, :].copy(), 0.0)
    n2 = np.zeros(A.n, complex)
    n = M(A, (y * M(A, y.c.conj(), 0.0)).c, 0.0)
    for _ in range(6):
        w = M(A, (w * (3.0 - n * w * w) * 0.5).c, 0.0)
    return M(A, w.c.real + 0j, 0.0)

def half(A, z, w):
    p = z * w
    n = p.c[0, 0]
    v = M(A, p.c / n, 0.0)
    y = A.of(1.0)
    for _ in range(6):
        y = M(A, (y * (3.0 - v * y * y) * 0.5).c, 0.0)
    h = cmath.sqrt(1 / n)
    h = h if (h * z.c0()).real > 0 else -h
    g = M(A, y.c * h, 0.0)
    o = []
    for r in (z, w):
        u = g * r
        s = rscale(A, u)
        m = s * u
        k = m.c0()
        o.append((k.real - m.rad()) / abs(k))
    return o

def disc(K, A, Y, pr, xc, R):
    return P.chain(K.cls, A, *pr, Y, A.xi(R) + xc)
