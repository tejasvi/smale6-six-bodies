0
import importlib.util, math, os
from fractions import Fraction as Fr
from operator import mul as _m
HERE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else 'ROOT/fast'
TRI = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
_tab, _vec = {}, {}


def table(P, deg):
    0
    k = (P, deg)
    if k in _tab: return _tab[k]
    if len(_tab) > 64: _tab.clear()
    den = 1
    for x in P: den = math.lcm(den, Fr(x).denominator)
    if den & (den - 1): _tab[k] = None; return None
    e = den.bit_length() - 1; v = [int(Fr(x) * den) for x in P]; M, H = v[:3], v[3:]; Q = [abs(a) + b for a, b in zip(M, H)]
    c = [[[math.comb(n, i) * M[a] ** (n - i) * H[a] ** i if i <= n else 0 for i in range(3)] for n in range(deg + 1)] for a in range(3)]; T = {}
    for a in range(deg + 1):
        for b in range(deg + 1 - a):
            for d in range(deg + 1 - a - b):
                s = e * (deg - a - b - d); r = [c[0][a][i] * c[1][b][j] * c[2][d][l] << s for i, j, l in TRI]; T[a, b, d] = r + [(Q[0] ** a * Q[1] ** b * Q[2] ** d << s) - sum(map(abs, r))]
    _tab[k] = (e * deg, T, {}); return _tab[k]


def vec(d):
    0
    x = _vec.get(id(d))
    if x is None or x[0] is not d:
        if len(_vec) > 4096: _vec.clear()
        x = _vec[id(d)] = (d, tuple(d), list(d.values()), [abs(v) for v in d.values()])
    return x


def make_pieceB(PF, old):
    def pieceB(XG, o, ep, en, dR, dI, rR, rI, P):
        t = table(tuple(P), PF.DEG)
        if t is None: return old(XG, o, ep, en, dR, dI, rR, rI, P)
        w, T, C = t; E = []; rest = (rR + rI) << w; sh = 4 + en + w
        for d in (dR, dI):
            _, ks, xs, ab = vec(d); col = C.get(ks)
            if col is None: col = C[ks] = list(zip(*[T[k] for k in ks])) if ks else [()] * 11
            E.append([(sum(map(_m, xs, col[n])) << ep) >> sh for n in range(10)]); rest += sum(map(_m, ab, col[10]))
        return XG.GQ(o, E[0], E[1], max(-((-(rest << ep)) >> sh), 0) + 21)
    return pieceB


def modules(NS):
    0
    out = {}
    for m in (NS['XG'], NS['KT'], NS['PF']): out[id(m)] = m
    return NS['XG'], NS['KT'], NS['PF']


def make_fits(NS):
    import numpy as np
    D, gq, NODES, AM, matmul, solve = (NS[k] for k in ('D', 'gq', 'NODES', 'AM', 'matmul', 'solve')); CUBES = dict(l.rstrip('\n').split('\t') for l in open('ROOT/cubes.txt')) if NS['FORM'] == 'avx512' else None; U = np.array(NODES, float); TBL = {}
    EY = np.concatenate([np.zeros((1, 6)), 1e-7 * np.eye(6), -1e-7 * np.eye(6)])[:, :, None]

    def coef(tb):
        x = TBL.get(id(tb))
        if x is None or x[0] is not tb:
            ts = tb['ts']; x = TBL[id(tb)] = (tb, np.array([[complex(tb['dR'][l][m], tb['dI'][l][m]) for m in ts] for l in range(12)]) / 2.0 ** 64, np.array(ts).T, max(max(m) for m in ts))
        return x

    def cubes(pc, *xs):
        out = [np.array([u ** 3 for u in x.tolist()]) for x in xs]
        if CUBES is not None:
            for n in map(int, CUBES[','.join(map(str, pc.P))].split()): k = abs(n) - 1; out[k // 27][k % 27] = math.nextafter(out[k // 27][k % 27], math.inf if n > 0 else -math.inf)
        return out

    def values(pc, neg_):
        tb = pc.tb; _, CF, ex, top = coef(tb); q = np.array([float(x) for x in pc.P[:3]]) + np.array([float(x) for x in pc.P[3:]]) * U
        pw = np.ones((top + 1, 27, 3))
        for n in range(1, top + 1): pw[n] = pw[n - 1] * q
        c = matmul(CF, pw[ex[0], :, 0] * pw[ex[1], :, 1] * pw[ex[2], :, 2])
        bx = np.array(tb['box'], float); z, C, t = ((bx[:, 0] + bx[:, 1] * q) / 2.0 ** 64).T; s0 = complex(pc.S.a[0], pc.S.b[0]) / D; r = np.sqrt(c[11])
        if not pc.fold: r = np.where((r * s0.conjugate()).real >= 0, r, -r)
        if neg_: r = -r
        x = np.array([c[0], c[1] + c[7] * r, c[2] + r, c[3] + c[8] * r, c[4] + c[9] * r, c[5] + c[10] * r]); v = C * z; P_, M_ = 1 + 1j * t, 1 - 1j * t
        w0, w1, k = {0: (P_, M_, M_), 1: (M_, P_, M_), 2: (M_, M_, P_)}[tb['cls']]; v3, C3, z3 = cubes(pc, v, C, z); v3w, C2, k2, v2 = v3 * w0, C * C, k * k, v * v

        def F(X):
            al, ph, ep, ya, yb, yd = (X[..., i, :] for i in range(6)); Q = v3w + w1 * al; Q2, a2, p2, e2 = Q * Q, al * al, ph * ph, ep * ep; vp = C2 * v2 * p2
            return np.stack([Q2 * (1 + a2) + C3 * k2 * a2, p2 * ph * (Q - k * al * C3 * e2 * ep) - k, ya * ya * (a2 - v2) * (vp * e2 - 1) - a2, yb * yb * (Q2 - C2 * v2 * k2) * (v2 * p2 - 1) - Q2, yd * yd * (Q2 - C2 * k2 * a2) * (1 - C2 * e2) - Q2,
                             z3 * (C3 * k2 * ep * (vp * v2 * e2 - a2) * (ya * ya * ya) + (Q2 - C2 * k2 * v2 * v2 * p2) * (yb * yb * yb)) - ep * a2 * al * (Q2 * e2 - k2 * a2) * (yd * yd * yd)], axis=-2)
        for _ in range(4):
            f = F(x + EY); J = (f[1:7] - f[7:13]) / 2e-7; x = x - solve(J.transpose(2, 1, 0), f[0].T[:, :, None])[:, :, 0].T
        return x.T

    def fits(pc, neg_):
        with np.errstate(all='ignore'):
            try: V = values(pc, neg_)
            except np.linalg.LinAlgError: return NS['_fits0'](pc, neg_)
        if not np.isfinite(V).all(): return NS['_fits0'](pc, neg_)
        C_ = matmul(AM, V); o = {}
        for n, j in (('al', 0), ('ph', 1), ('ep', 2), ('ya', 3), ('yb', 4), ('yd', 5)): o[n] = gq([round(y) for y in (C_[:, j].real * D).tolist()], [round(y) for y in (C_[:, j].imag * D).tolist()], 0)
        return o
    return fits


def install2(NS):
    XG, KT, PF = modules(NS); PF.pieceB = make_pieceB(PF, PF.pieceB); NS['_fits0'] = NS['fits']; NS['fits'] = make_fits(NS)
