"""tables.py: the points and weights of fixed.py and fixed.c, plain python: tenth roots of unity, 27 points and the least squares over them, powers."""
import math
from fractions import Fraction as Fr

N = 11


def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


M6, M2 = monos(6), monos(2)
s5 = math.sqrt(5.0)
c36, c72, s36, s72 = (1 + s5) / 4, (s5 - 1) / 4, math.sqrt(10 - 2 * s5) / 4, math.sqrt(10 + 2 * s5) / 4
WR = [1.0, c36, c72, -c72, -c36, -1.0, -c36, -c72, c72, c36]
WI = [0.0, s36, s72, s72, s36, 0.0, -s36, -s72, -s72, -s36]
UR = [[WR[a], WR[b], WR[c]] for a in range(10) for b in range(10) for c in range(10)]
UI = [[WI[a], WI[b], WI[c]] for a in range(10) for b in range(10) for c in range(10)]


def _fit():
    """least squares over the 27 points {-.9, 0, .9}^3 with the monomials of degree at most 2, solved exactly"""
    P = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
    A = [[Fr(9, 10) ** sum(m) * u[0] ** m[0] * u[1] ** m[1] * u[2] ** m[2] for m in M2] for u in P]
    n = len(M2)
    G = [[sum(A[k][i] * A[k][j] for k in range(27)) for j in range(n)] + [A[k][i] for k in range(27)] for i in range(n)]
    for k in range(n):
        p = next(i for i in range(k, n) if G[i][k] != 0)
        G[k], G[p] = G[p], G[k]
        G[k] = [v / G[k][k] for v in G[k]]
        for i in range(n):
            if i != k and G[i][k] != 0:
                f = G[i][k]
                G[i] = [v - f * w for v, w in zip(G[i], G[k])]
    return [[float(v) for v in G[i][n:]] for i in range(n)], [[.9 * v for v in u] for u in P]


FIT, P27 = _fit()


def _powers():
    """u^m0 v^m1 w^m2 at the 1000 points, real and imaginary parts, for the monomials of degree at most 2"""
    r = []
    for m in M2:
        X, Y = [], []
        for p, q in zip(UR, UI):
            x, y = 1.0, 0.0
            for b in range(3):
                for _ in range(m[b]):
                    x, y = x * p[b] - y * q[b], x * q[b] + y * p[b]
            X.append(x)
            Y.append(y)
        r.append((X, Y))
    return r


Q2 = _powers()
