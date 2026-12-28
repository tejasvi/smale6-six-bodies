#!/usr/bin/env python3
"""THE FLAT CHART next to a pole surface T(i;j,k), fourth body l, in the unknowns of chart Z_l. n_a = m_a^(-1/2); parameters  t = n_k / (n_j + n_k),  g = n_i / (n_j + n_k)  (the surface is g = 1),  lam = m_l / m_j.
  masses up to a common factor, polynomials:  M_i = t^2 (1-t)^2,  M_j = g^2 t^2,  M_k = g^2 (1-t)^2,  M_l = lam g^2 t^2;   places 0 1 2 3 = i j k l;  x = (z_i, z_j, z_k, s, r_ij, r_ik, r_jk, q_i, q_j, q_k), z_a = d_a d_l, s^3 = d_l^2, r_ab = R_ab / s^2, q_a = R_al
"""
import numpy as np
PR = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; IX = {p: 4 + n for n, p in enumerate(PR)}
def fourth(i, j, k): return ({0, 1, 2, 3} - {i, j, k}).pop()
TXT = '''NX = 10
NP = 3
PARAMS = ("t", "g", "lam")


def rows(x, p):
    x0, x1, x2, x3, x4, x5, x6, x7, x8, x9 = x
    t, g, lam = p
    u = 1 - t
    t2 = t * t
    u2 = u * u
    g2 = g * g
    M0 = t2 * u2
    M1 = g2 * t2
    M2 = g2 * u2
    M3 = lam * M1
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
def rowsfile(i, j, k, fn): open(fn, 'w').write('"""flat chart, places 0 1 2 3 = i j k l of T(i;j,k); the same rows for every surface; first use T(%d;%d,%d)"""\n' % (i, j, k) + TXT)
def par(i, j, k, m):   # m = (m1, m2, m3), m0 = 1 -> (t, g, lam)
    l = fourth(i, j, k); M = np.r_[1., m]; n = M ** -.5; N = n[j] + n[k]; return np.array([n[k] / N, n[i] / N, M[l] / M[j]])
def masses(i, j, k, p):   # -> m1, m2, m3 with m0 = 1
    l = fourth(i, j, k); t, g, lam = p; M = np.zeros(4); M[i] = g ** -2.; M[j] = (1 - t) ** -2.; M[k] = t ** -2.; M[l] = lam * M[j]; return M[1:] / M[0]
def Mp(p): t, g, lam = p; return np.array([t * t * (1 - t) ** 2, g * g * t * t, g * g * (1 - t) ** 2, lam * g * g * t * t])   # places i j k l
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
