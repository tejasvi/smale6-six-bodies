"""scaled_nodes.py: the zeros at the nodes of a cell of the far chart, followed in the scaled unknowns of chart_scaled.py
(z = -1 + sk^3 z1, G = G1 / ka, R23 = R1 / ka, e^3 - mu^3 (1 + be)^3 = sk^3 D, sk = sqrt ka).  Where the third mass is large two solutions differ by one percent and less in the
unknowns of chart_far.py, and Newton's method jumps between them; in the scaled unknowns they are far apart.  The certificate and its exact test are the same.
Third powers of real numbers: the library that took them when our files were made is up to one unit of the last place away from the rounded power.  The tables name this for each power that
occurs in a cell (0 the rounded power, + and - one unit above and below): for sk and e at the centre, then for the 9 or 11 values of sk at the nodes, in rising order."""
import math
from fractions import Fraction
import numpy as np

_K = {}
NMAX = 400


def scaled_kernel(Kernel, kind):
    if kind not in _K:
        import chart_scaled
        _K[kind] = Kernel(chart_scaled, kind=kind)      # only its values, derivatives and Newton steps are used
    return _K[kind]


def cube(v, sign):
    r = float(Fraction(float(v)) ** 3); return r if sign == '0' else math.nextafter(r, math.inf if sign == '+' else -math.inf)


def pq(P):      # (mu, eta, ka) -> (mu, t, sk)
    P = np.atleast_2d(P); return np.stack([P[:, 0], 1 - P[:, 1], np.sqrt(P[:, 2])], 1)
def to_s(X, P, signs):      # one point
    X = np.atleast_2d(X); q = pq(P); mu, t, sk = q.T; e = t - mu; s3 = np.array([cube(sk[0], signs[0])]); ka = sk * sk; al, be, S, z, R03, G, R23, w, k, U, V = X.T
    return np.stack([al, be, S, (1 + z) / s3, R03, ka * G, ka * R23, w, k, U, V, (np.array([cube(e[0], signs[1])]) - (mu * (1 + be)) ** 3) / s3], 1)
def to_o(Y, P, signs):      # the nodes
    q = pq(P); mu, t, sk = q.T; v, place = np.unique(sk, return_inverse=True); s3 = np.array([cube(a, b) for a, b in zip(v, signs[2:], strict=True)])[place.reshape(-1)]
    ka = sk * sk; al, be, S, z1, R03, G1, R1, w, k, U, V, D = Y.T; return np.stack([al, be, S, s3 * z1 - 1, R03, G1 / ka, R1 / ka, w, k, U, V], 1)
def inside(K, g, Z1, P, tol=.15):      # Newton's first step is already nearly the whole correction
    f, J = K.FJ(g, P)
    if not np.all(np.isfinite(J)) or not np.all(np.isfinite(Z1)): return False
    st = K.solve(J, f); return not np.any(np.max(np.abs(Z1 - g + st), axis=1) > tol * np.max(np.abs(Z1 - g), axis=1) + 1e-10 * np.maximum(1., np.max(np.abs(Z1), axis=1)))
def way(K, p0, V, y0, first=4):
    """scaled states at p0 + v for all rows v of V (old parameters), together along t = 0 .. 1"""
    n = len(V); T, Y, t, h, cnt = [0.], [np.tile(y0, (n, 1))], 0., 1. / first, 0
    while t < 1 - 1e-12:
        cnt += 1
        if cnt > NMAX: return None
        s = min(h, 1 - t); tn = t + s; m = min(len(T), 4); g = np.zeros_like(Y[0]); P = pq(p0 + tn * V)
        for i in range(m):
            w = 1.
            for j in range(m):
                if j != i: w *= (tn - T[-1 - j]) / (T[-1 - i] - T[-1 - j])
            g = g + w * Y[-1 - i]
        Z1, r, _ = K.newton(g, P, 8, 1e-13)
        if not (np.all(np.isfinite(Z1)) and np.max(r) < 1e-7 and inside(K, g, Z1, P)):
            h = s / 2
            if h < 1e-4: return None
            continue
        t = tn; T.append(t); Y.append(Z1); h = min(.5, 1.6 * s)
    return Y[-1]


def nodes(s, p0, H, x0, signs):
    KK = scaled_kernel(type(s), s.kind); p0, H = np.array(p0, float)[None], np.array(H, float)[None]; y0, r, _ = KK.newton(to_s(x0, p0, signs), pq(p0), 12, 1e-14)
    if not r[0] < 1e-9: return None
    Z = way(KK, p0, H * s.U27, y0[0])
    if Z is None: return None
    P = p0 + H * s.U; g = s.Q @ (s.P27 @ Z); Z1, r, _ = KK.newton(g, pq(P), 8, 1e-14)
    if not (np.max(r) < 1e-7 and inside(KK, g, Z1, pq(P))):
        Z1 = way(KK, p0, H * s.U, y0[0])
        if Z1 is None: return None
    return s.newton(to_o(Z1, P, signs), P, 5, 1e-15)
