"""fixed.py: centre and inverse Jacobian of a cell as polynomials, by operations in a fixed order.
Only + - * / and sqrt on real 64-bit numbers are used, each rounded by itself (IEEE 754), complex numbers are pairs of real arrays, sums run term by term:
so every machine gives the same numbers.

coefficients(rows, p0, H, z0): the root of the eleven equations rows(z, p) = 0 near z0 is followed over the box p0 +- H (three parameters) to the 1000 points p0 + H * (u, v, w),
u, v, w tenth roots of unity; Fourier sums give the Taylor coefficients of the root (degree at most 6) and of the inverse Jacobian (degree at most 2)."""
import math
from fractions import Fraction as Fr
import numpy as np

N = 11


def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


M6, M2 = monos(6), monos(2)
s5 = math.sqrt(5.0)
c36, c72, s36, s72 = (1 + s5) / 4, (s5 - 1) / 4, math.sqrt(10 - 2 * s5) / 4, math.sqrt(10 + 2 * s5) / 4
WR = [1.0, c36, c72, -c72, -c36, -1.0, -c36, -c72, c72, c36]
WI = [0.0, s36, s72, s72, s36, 0.0, -s36, -s72, -s72, -s36]
UR = np.array([[WR[a], WR[b], WR[c]] for a in range(10) for b in range(10) for c in range(10)])
UI = np.array([[WI[a], WI[b], WI[c]] for a in range(10) for b in range(10) for c in range(10)])


class C:
    """values (and the eleven derivatives, or None) at all points"""
    __slots__ = ('r', 'i', 'gr', 'gi')

    def __init__(s, r, i, gr=None, gi=None):
        s.r, s.i, s.gr, s.gi = r, i, gr, gi

    def __add__(s, o):
        if not isinstance(o, C):
            o = complex(o)
            return C(s.r + o.real, s.i + o.imag, s.gr, s.gi)
        if s.gr is None:
            return C(s.r + o.r, s.i + o.i, o.gr, o.gi)
        if o.gr is None:
            return C(s.r + o.r, s.i + o.i, s.gr, s.gi)
        return C(s.r + o.r, s.i + o.i, s.gr + o.gr, s.gi + o.gi)
    __radd__ = __add__

    def __neg__(s):
        return C(-s.r, -s.i, None if s.gr is None else -s.gr, None if s.gr is None else -s.gi)

    def __sub__(s, o):
        if not isinstance(o, C):
            return s + (-complex(o))
        if o.gr is None:
            return C(s.r - o.r, s.i - o.i, s.gr, s.gi)
        if s.gr is None:
            return C(s.r - o.r, s.i - o.i, -o.gr, -o.gi)
        return C(s.r - o.r, s.i - o.i, s.gr - o.gr, s.gi - o.gi)

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        if not isinstance(o, C):
            o = complex(o)
            a, b = o.real, o.imag
            if b == 0:
                return C(a * s.r, a * s.i, None if s.gr is None else a * s.gr, None if s.gr is None else a * s.gi)
            f = lambda x, y: (a * x - b * y, a * y + b * x)
            return C(*f(s.r, s.i)) if s.gr is None else C(*f(s.r, s.i), *f(s.gr, s.gi))
        a, b, c, d = s.r, s.i, o.r, o.i
        r, i = a * c - b * d, a * d + b * c
        if s.gr is None and o.gr is None:
            return C(r, i)
        gr = gi = None
        if s.gr is not None:
            gr, gi = s.gr * c - s.gi * d, s.gr * d + s.gi * c
        if o.gr is not None:
            hr, hi = o.gr * a - o.gi * b, o.gr * b + o.gi * a
            gr, gi = (hr, hi) if gr is None else (gr + hr, gi + hi)
        return C(r, i, gr, gi)
    __rmul__ = __mul__


def jet(rows, Zr, Zi, Pr, Pi):
    """rows and Jacobian at B points: Zr, Zi of shape (N, B); Pr, Pi of shape (3, B)"""
    B = Zr.shape[1]
    E = np.zeros((N, N, B))
    for k in range(N):
        E[k, k] = 1.0
    O = np.zeros((N, B))
    F = rows([C(Zr[k], Zi[k], E[k], O) for k in range(N)], [C(Pr[b], Pi[b]) for b in range(3)])
    fr, fi = np.empty((N, B)), np.empty((N, B))
    Jr, Ji = np.zeros((N, N, B)), np.zeros((N, N, B))
    for a, f in enumerate(F):
        fr[a], fi[a] = f.r, f.i
        if f.gr is not None:
            Jr[a], Ji[a] = f.gr, f.gi
    return fr, fi, Jr, Ji


def solve(Ar, Ai, Br, Bi):
    """Gauss elimination with row pivots at every point; A of shape (N, N, B), right sides (N, K, B); gives the solutions in place of the right sides"""
    n = Ar.shape[0]
    Mr, Mi = np.concatenate([Ar, Br], 1), np.concatenate([Ai, Bi], 1)
    q = np.arange(Mr.shape[2])
    for k in range(n):
        p = k + np.argmax(Mr[k:, k] * Mr[k:, k] + Mi[k:, k] * Mi[k:, k], 0)
        for M in (Mr, Mi):
            t = M[p, :, q]
            M[p, :, q] = M[k].T
            M[k] = t.T
        pr, pi = Mr[k, k].copy(), Mi[k, k].copy()
        d = pr * pr + pi * pi
        ir, ii = pr / d, -pi / d
        xr, xi = Mr[k, k + 1:], Mi[k, k + 1:]
        yr, yi = xr * ir - xi * ii, xr * ii + xi * ir
        Mr[k, k + 1:], Mi[k, k + 1:] = yr, yi
        for a in range(n):
            if a != k:
                fr, fi = Mr[a, k].copy(), Mi[a, k].copy()
                Mr[a, k + 1:] -= fr * yr - fi * yi
                Mi[a, k + 1:] -= fr * yi + fi * yr
    return Mr[:, n:], Mi[:, n:]


def newton(rows, Zr, Zi, Pr, Pi, its, tol):
    Zr, Zi = Zr.copy(), Zi.copy()
    for _ in range(its):
        fr, fi, Jr, Ji = jet(rows, Zr, Zi, Pr, Pi)
        dr, di = solve(Jr, Ji, fr[:, None], fi[:, None])
        dr, di = dr[:, 0], di[:, 0]
        Zr -= dr
        Zi -= di
        s = np.maximum(1.0, np.max(np.maximum(np.abs(Zr), np.abs(Zi)), 0))
        if np.all(np.max(np.maximum(np.abs(dr), np.abs(di)), 0) <= tol * s):
            break
    return Zr, Zi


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
    return [[float(v) for v in G[i][n:]] for i in range(n)], np.array([[.9 * v for v in u] for u in P])


FIT, P27 = _fit()


def _powers():
    r = []
    for m in M2:
        x, y = np.ones(1000), np.zeros(1000)
        for b in range(3):
            for _ in range(m[b]):
                x, y = x * UR[:, b] - y * UI[:, b], x * UI[:, b] + y * UR[:, b]
        r.append((x, y))
    return r


Q2 = _powers()


def fourier(X, Y, D):
    """Taylor coefficients of degree at most D of X + iY, arrays of shape (K, 1000)"""
    K = X.shape[0]
    X, Y = X.reshape(K, 10, 10, 10), Y.reshape(K, 10, 10, 10)
    for ax in (3, 2, 1):
        A, B = [], []
        for k in range(D + 1):
            r = i = 0.0
            for a in range(10):
                w, v = WR[a * k % 10], -WI[a * k % 10]
                x, y = np.take(X, a, ax), np.take(Y, a, ax)
                r = r + (x * w - y * v)
                i = i + (x * v + y * w)
            A.append(r / 10)
            B.append(i / 10)
        X, Y = np.stack(A, ax), np.stack(B, ax)
    return X, Y


def coefficients(rows, p0, H, z0):
    p0, H = [float(v) for v in p0], [float(v) for v in H]
    Zr, Zi = newton(rows, np.array([[z.real] for z in z0]), np.array([[z.imag] for z in z0]), np.array([[v] for v in p0]), np.zeros((3, 1)), 30, 1e-15)
    Zr, Zi = np.repeat(Zr, 27, 1), np.repeat(Zi, 27, 1)
    for t in (.5, 1.):
        Zr, Zi = newton(rows, Zr, Zi, np.array([p0[b] + H[b] * t * P27[:, b] for b in range(3)]), np.zeros((3, 27)), 12, 1e-12)
    Xr, Xi = np.zeros((N, 1000)), np.zeros((N, 1000))
    for m in range(len(M2)):
        a = b = 0.0
        for k in range(27):
            a = a + FIT[m][k] * Zr[:, k]
            b = b + FIT[m][k] * Zi[:, k]
        x, y = Q2[m]
        Xr += a[:, None] * x - b[:, None] * y
        Xi += a[:, None] * y + b[:, None] * x
    Pr, Pi = np.array([p0[b] + H[b] * UR[:, b] for b in range(3)]), np.array([H[b] * UI[:, b] for b in range(3)])
    Xr, Xi = newton(rows, Xr, Xi, Pr, Pi, 14, 1e-14)
    _, _, Jr, Ji = jet(rows, Xr, Xi, Pr, Pi)
    I = np.zeros((N, N, 1000))
    for k in range(N):
        I[k, k] = 1.0
    Yr, Yi = solve(Jr, Ji, I, np.zeros((N, N, 1000)))
    Cr, Ci = fourier(Xr, Xi, 6)
    Dr, Di = fourier(Yr.reshape(N * N, 1000), Yi.reshape(N * N, 1000), 2)
    ce = [[[float(A[l][m]) for m in M6] for A in (Cr, Ci)] for l in range(N)]
    ye = [[[[float(A[a * N + j][m]) for m in M2] for A in (Dr, Di)] for j in range(N)] for a in range(N)]
    return ce, ye
