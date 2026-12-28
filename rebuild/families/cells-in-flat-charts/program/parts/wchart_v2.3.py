#!/usr/bin/env python3
"""THE CHART WITH THE CROSSING SURFACE AS THE PLANE V = 2, in front of an escape surface S(i;j,k), fourth body l; unknowns and rows of chart Z_l:
  t = (m_j / m_k)^(1/2),   p with g = 1 + 4 p^3 (g = (m_j m_k)^(3/2) / (m_i (m_j + m_k)^2), S is p = 0; tau = (g^2 - 1)^(1/3) = 2 p (1 + 2 p^3)^(1/3)),   V = m_l t g / (m_i p (2 + 3 t^2))
  the zeros of S(0;2,3) move fastest at m1 x g / (2 p) = 2 (1 + 1.475 t^2), t from .12 to .35, p up to .2 (family 0+ 2+ 0- 2- within .001; family 1+ 1- drifts by .5 percent with p), so tau / (m1 x) = .488 is V = 2.
  masses up to a common factor, polynomials:  M_i = t^3 g,  M_j = t^2 g^2 w^2,  M_k = g^2 w^2,  M_l = t^2 p V f;  w = 1 + t^2, g = 1 + 4 p^3, f = 2 + 3 t^2."""
import numpy as np
PR = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; IX = {p: 4 + n for n, p in enumerate(PR)}
def fourth(i, j, k): return ({0, 1, 2, 3} - {i, j, k}).pop()
TXT = '''NX = 10
NP = 3
PARAMS = ("t", "p", "V")


def rows(x, p):
    x0, x1, x2, x3, x4, x5, x6, x7, x8, x9 = x
    t, q, v = p
    t2 = t * t
    w = 1 + t2
    g = 1 + 4 * (q * q * q)
    gw = g * w
    M2 = gw * gw
    M0 = t2 * t * g
    M1 = t2 * M2
    M3 = t2 * (q * v) * (2 + 3 * t2)
    b0 = M0 * x0
    b1 = M1 * x1
    b2 = M2 * x2
    ms = M3 * x3
    s2 = x3 * x3
    s3 = s2 * x3
    A0 = b1 * x4 + b2 * x5 + ms * x7
    A1 = b0 * x4 + b2 * x6 + ms * x8
    A2 = b0 * x5 + b1 * x6 + ms * x9
    v4 = x4 * (s3 + x0 * x1)
    v5 = x5 * (s3 + x0 * x2)
    v6 = x6 * (s3 + x1 * x2)
    v7 = x7 * (1 + x0)
    v8 = x8 * (1 + x1)
    v9 = x9 * (1 + x2)
    return [b0 + b1 + b2 + ms * s2, A1 - A0, A2 - A0, b0 * x7 + b1 * x8 + b2 * x9 - s2 * A0, v4 * v4 * x4 - 1, v5 * v5 * x5 - 1, v6 * v6 * x6 - 1, v7 * v7 * x7 - 1, v8 * v8 * x8 - 1, v9 * v9 * x9 - 1]
'''
def rowsfile(i, j, k, fn): open(fn, 'w').write('"""chart (t, p, V) in front of S(i;j,k), places 0 1 2 3 = i j k l"""\n' + TXT)
def par(i, j, k, m):   # m = (m1, m2, m3), m0 = 1 -> (t, q, v)
    l = fourth(i, j, k); M = np.r_[1., m]; t = (M[j] / M[k]) ** .5; g = (M[j] * M[k]) ** 1.5 / (M[i] * (M[j] + M[k]) ** 2); q = np.cbrt((g - 1) / 4); return np.array([t, q, M[l] * t * g / (M[i] * (q if q else 1e-300) * (2 + 3 * t * t))])
def gq(q): return 1 + 4 * q ** 3
def masses(i, j, k, p):   # -> m1, m2, m3 with m0 = 1
    l = fourth(i, j, k); t, q, v = p; g = gq(q); w2 = (1 + t * t) ** 2; M = np.zeros(4); M[i] = 1.; M[j] = g * w2 / t; M[k] = g * w2 / t ** 3; M[l] = q * v * (2 + 3 * t * t) / (t * g); return M[1:] / M[0]
def Mp(p): t, q, v = p; w2 = (1 + t * t) ** 2; g = gq(q); return np.array([t ** 3 * g, t * t * g * g * w2, g * g * w2, t * t * q * v * (2 + 3 * t * t)])   # places i j k l
def onsurf(i, j, k, m): m = np.array(m, float); m[i] = (m[j] * m[k]) ** 1.5 / (m[j] + m[k]) ** 2; return m
def exps(i, j, k): return {i: (3, 0, 1, 0, 0, 0), j: (2, 2, 2, 0, 0, 0), k: (0, 2, 2, 0, 0, 0), fourth(i, j, k): (2, 0, 0, 1, 1, 1)}   # M_a = t^a w^b g^c p^d V^e f^h
def ivals(c, h): a, b = c[0] - h[0], c[0] + h[0]; d, e = c[1] - h[1], c[1] + h[1]; return [(a, b), (1 + a * a, 1 + b * b), (gq(d), gq(e)), (d, e), (c[2] - h[2], c[2] + h[2]), (2 + 3 * a * a, 2 + 3 * b * b)]
NG = 6
def LN(p): return np.array([1.2 * np.log(p[0]), .7 * np.log(p[1]), 1. * np.log(p[2])])
NAME = 'U'
def fromP(i, j, k, u, m, turn=0):
    l = fourth(i, j, k); s = np.exp(2 / 3 * np.log(complex(u[l]))) * np.exp(2j * np.pi / 3 * turn); R = lambda a, b: u[IX[(min(a, b), max(a, b))]]
    return par(i, j, k, m), np.array([u[a] * u[l] for a in (i, j, k)] + [s, R(i, j) / s ** 2, R(i, k) / s ** 2, R(j, k) / s ** 2, R(i, l), R(j, l), R(k, l)], complex)
def toP(i, j, k, x):   # one of the two states over the chart point (sign of d_l)
    l = fourth(i, j, k); s = x[3]; u = np.zeros(10, complex); u[l] = s ** 1.5
    for a, z in zip((i, j, k), x[:3]): u[a] = z / u[l]
    for (a, b), v in zip(((i, j), (i, k), (j, k)), x[4:7]): u[IX[(min(a, b), max(a, b))]] = v * s * s
    for a, v in zip((i, j, k), x[7:]): u[IX[(min(a, l), max(a, l))]] = v
    return u
W3 = np.exp(2j * np.pi / 3)
def ST(p, x):   # S = sum M_a M_b, T = sum M_a M_b R_ab
    M = Mp(p); S = M[0] * M[1] + M[0] * M[2] + M[0] * M[3] + M[1] * M[2] + M[1] * M[3] + M[2] * M[3]; return S, x[3] ** 2 * (M[0] * M[1] * x[4] + M[0] * M[2] * x[5] + M[1] * M[2] * x[6]) + M[3] * (M[0] * x[7] + M[1] * x[8] + M[2] * x[9])
def hold(p, x): S, T = ST(p, x); return min(float((1 - w * T / S).real) for w in (1, W3, W3.conjugate()))
