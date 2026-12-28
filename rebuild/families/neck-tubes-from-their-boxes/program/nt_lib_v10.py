#!/usr/bin/env python3
"""nt_lib_v10.py = nt_lib_v9.py + kern_red (reduced exclusion K / xi, K / eta, single and pair) + rootin (does a centre polynomial vanish at a real point of the box?).  v9 text:
nt_lib_v9.py = nt_lib_v7.py with ck_v6: weight U (k = e U2), route T2 (Im M not 0) and route H by one kernel (routes_TH).  v7 text:
nt_lib_v7.py = nt_lib_v6.py with ck_v4 (weight I: d = e^2); nt_lib_v6.py = nt_lib_v5.py + weight I for large zeros and the exclusion route M5 not real (m5r) from ck_v3.  v5 text:
nt_lib_v5.py: search kit for the compact w-free rows with weight k (ck_v1.py: charts 'S', 'W', 'O'), kit PK2 (pk2fast_v3), singles and pairs, WITH THE EXACT EXCLUSION in the same C arithmetic.
  common(p)                all named zeros (without HR) on ONE route at p = (e, s, v): dict name -> plain values u2, u3, x, y, c12, c13, c23
  chart(P, p)              weight whose xi, eta are nearest to size 1;  to_ck(wt, P, p) -> U2, V3, xi, eta, a, b, h, 1/3
  tube(wt, x, p0, H, st)   single certificate;   tube2(wt, J, xa, xb, p0, H, st) pair certificate (16 unknowns)
  excl(..)                 for q in K, Kf, U2, U3, xi, eta (pair: norm A^2 - D B^2): w = polynomial of degree DY fitted to 1 / q on the centre polynomial; bound of |w q - 1| over the whole tube:
                           |w q(centre) - 1| (kernel norm A of the rows w q - 1) + slopes x radii (kernel norm B; it contains the identity, so 1 x own radius is added); below 1 => q is not 0 on the tube.
Folders by env NT_ROOT (kit tree) and NT_NP."""
import os
import sys

import numpy as np

for _p in (os.path.dirname(os.path.abspath(__file__)),):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import openval_nt_v1 as W  # noqa: E402
import pk2fast_v3 as PF  # noqa: E402
import pk2_gen_v7 as G7  # noqa: E402
import ck_v7 as CK  # noqa: E402
import pair_lib_v1 as PL  # noqa: E402
GN = W.GN
SD = PF.SD
QN = ['K', 'Kf', 'U2', 'U3', 'xi', 'eta']
SGN = np.array([1, 1, 1, 1, -1, -1, -1, 1.])
_KER = {}


def setup():
    if not W.NAMED:
        W.NAMED, W.EB = W.corner_set()
    return W.NAMED


def plain(ch, Z, p):
    e, s, v = p
    u2 = e * Z[0]
    k = {'O': 1., 'Oa': u2 ** 2, 'S': e * s}[ch]
    return np.array([u2, e * Z[1]] + [k * z for z in Z[2:7]], complex)


def common(p, want=116):
    best = {}
    for r in W.ROUTES:
        V = {}
        for nm, c in setup().items():
            if nm.startswith('HR'):
                continue
            Z = W.carry(nm, p, r)
            if Z is not None:
                V[nm] = plain(c['chart'], Z, p)
        if len(V) > len(best):
            best = V
        if len(best) >= want:
            break
    return best


def to_ck(wt, P, p):
    e, s, v = p
    if wt == 'I':
        d = e * e
        u2, u3, x, y, c12, c13, c23 = P
        pp, qq = u2 / (d * x), u3 / (d * y)
        h = c23 * e * d * d * pp * qq / (u2 * u3)
        return np.array([u2 / e, (u3 / e - 1j * u2 / e) / (e ** 3 * s ** 3), pp, qq, c12 / u2, c13 / u3, h / (d * pp * qq), 1 / 3.], complex)
    k = P[0] if wt == 'U' else CK.KW[wt](e, s)
    u2, u3, x, y, c12, c13, c23 = P
    U2, U3 = u2 / e, u3 / e
    xi, et = x / (k * u2), y / (k * u3)
    return np.array([U2, (U3 - 1j * U2) / (e ** 3 * s ** 3), xi, et, c12 / x, c13 / y, c23 * e / (k * u2 * u3 * xi * et), 1 / 3.], complex)


def chart(P, p):
    e, s, v = p
    g = np.sqrt(abs(P[2] / P[0]) * abs(P[3] / P[1]))
    if g > 12:
        return 'I'
    return min('SWO', key=lambda w: abs(np.log(g / CK.KW[w](e, s))))


def _kern(tag, body, outB, N, st):
    key = (tag, st)
    if key not in _KER:
        class RM:
            NX = N
        old = (G7.load_rows, G7.chart_body)
        G7.load_rows = lambda p: RM
        G7.chart_body = lambda rm, n: (body, outB)
        try:
            K = PF.Kernel(tag, *st)
        finally:
            G7.load_rows, G7.chart_body = old
        K.MC = np.array([[np.prod(nd ** np.array(m)) for m in K.msC] for nd in K.U])
        _KER[key] = K
    return _KER[key]


def kern(wt, st, J=None):
    b, o, N = CK.body(wt)
    if J is None:
        return _kern('one_' + wt, b, o, N, tuple(st))
    return _kern('two_%s%d' % (wt, J), PL.pair_body(N, J, b), PL.pair_out(N, J, b, o), 2 * N, tuple(st))


def kern_x(wt, st, J=None, m5=False):
    """exclusion kernel: rows = the six quantities (pair: norms), then the constant 1"""
    kb, ko, N = CK.kill_body(wt)
    ko = ko[6:8] if m5 else ko[:6]
    if J is None:
        body, outs, n = list(kb), list(ko), N
    else:
        body = PL.pair_body(N, J, kb)
        st_ = PL.pair_t(N, J, kb)[1]
        n, m, outs = 2 * N, 2 * N + 3 + len(body), []
        for o in ko:
            x, x1 = st_[o]
            if x1 is None:
                outs.append(x)
                continue
            body += [('mul', x, x), ('mul', x1, x1), ('mul', 2 * N - 1, m + 1), ('sub', m, m + 2)]
            outs.append(m + 3)
            m += 4
    one = n + 3 + len(body)
    body = body + [('cst', 1, 0)]
    return _kern('x%d_%s%s' % (m5, wt, J), body, outs + [one] * (n - len(outs)), n, tuple(st))


def excl(X, r, p0, H):
    """largest-first list of the bounds |w q - 1| (must be < 1) of the six quantities over the tube of r = result of Kernel.cell"""
    N = X.N
    Pm = np.asarray(p0) + np.asarray(H) * X.U
    F, _ = X.FJ(X.MC @ r['sc'], Pm)
    cen = [G7.dy_poly({m: r['sc'][i, l] for i, m in enumerate(X.msC)}) for l in range(N)]
    z = ({}, {})
    Yd = [[z] * N for _ in range(N)]
    for j in range(6):
        w = X.PY @ (1 / F[:, j])
        Yd[j][j] = G7.dy_poly({m: w[i] for i, m in enumerate(X.msY)})
        Yd[j][6] = G7.dy_poly({(0, 0, 0): -1 + 0j})
    pdy = [G7.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]
    d = X.pack(cen, Yd, pdy)
    A, B = X.normA(d), X.normB(d, r['radN'])
    if A is None or B is None:
        return [float('inf')] * 6
    rad = [r['radN'][b] + r['radN'][N + b] for b in range(N)]
    return [((A[j] << SD) + sum((B[j * N + b] + ((1 << SD) if b == j else 0)) * rad[b] for b in range(N))) / 2.0 ** (2 * SD) for j in range(6)]


def m5r(X, r, p0, H):
    """route M5 not real for a SINGLE zero: M5 = N5 / (1 - x^3) x positive factor; N5 within rho of a polynomial c5(p) over the tube, |x^3| <= del; ratio (sum of |Im c5_m|, m != 0, + rho + |N5| del / (1 - del)) / |Im c5_0| < 1 => Im M5 != 0"""
    N = X.N
    Pm = np.asarray(p0) + np.asarray(H) * X.U
    F, _ = X.FJ(X.MC @ r['sc'], Pm)
    cen = [G7.dy_poly({m: r['sc'][i, l] for i, m in enumerate(X.msC)}) for l in range(N)]
    z = ({}, {})
    Yd = [[z] * N for _ in range(N)]
    one = G7.dy_poly({(0, 0, 0): 1 + 0j})
    c5 = X.PY @ F[:, 0]
    Yd[0][0], Yd[1][1] = one, one
    Yd[0][2] = G7.dy_poly({m: -c5[i] for i, m in enumerate(X.msY)})
    Yd[1][2] = G7.dy_poly({(0, 0, 0): -1 + 0j})
    pdy = [G7.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]
    d = X.pack(cen, Yd, pdy)
    A, B = X.normA(d), X.normB(d, r['radN'])
    if A is None or B is None:
        return float('inf')
    rad = [r['radN'][b] + r['radN'][N + b] for b in range(N)]
    q = [((A[j] << SD) + sum((B[j * N + b] + ((1 << SD) if b == j else 0)) * rad[b] for b in range(N))) / 2.0 ** (2 * SD) for j in range(2)]
    if q[1] >= .9:
        return float('inf')
    i0 = X.msY.index((0, 0, 0)) if (0, 0, 0) in X.msY else [tuple(m) for m in X.msY].index((0, 0, 0))
    big = float(np.sum(np.abs(c5))) + q[0]
    return (float(np.sum(np.abs(np.delete(c5.imag, i0)))) + q[0] + big * q[1] / (1 - q[1])) / max(abs(c5[i0].imag), 1e-300)


def kern_red(which, st, J=None):
    kb, ko, N = CK.red_body(which)
    return _norm('r%s' % which, kb, ko, N, st, J)


def _norm(tag, kb, ko, N, st, J):
    """kernel of six quantities + constant 1 (pair: norms A^2 - D B^2), as kern_x"""
    if J is None:
        body, outs, n = list(kb), list(ko), N
    else:
        body = PL.pair_body(N, J, kb)
        st_ = PL.pair_t(N, J, kb)[1]
        n, m, outs = 2 * N, 2 * N + 3 + len(body), []
        for o in ko:
            x, x1 = st_[o]
            if x1 is None:
                outs.append(x)
                continue
            body += [('mul', x, x), ('mul', x1, x1), ('mul', 2 * N - 1, m + 1), ('sub', m, m + 2)]
            outs.append(m + 3)
            m += 4
    one = n + 3 + len(body)
    return _kern('%s%s' % (tag, J), body + [('cst', 1, 0)], outs + [one] * (n - len(outs)), n, tuple(st))


_G11 = np.linspace(-1, 1, 11)
_GR = np.array(np.meshgrid(_G11, _G11, _G11, indexing='ij')).reshape(3, -1).T


def rootin(K, co):
    """smallest |polynomial| (coefficients co on K.msC) on the real box and the point: 11^3 grid, Gauss-Newton with box limits from the 12 best points"""
    ms = np.array(K.msC)
    pw = [np.stack([_GR[:, d] ** k for k in range(K.DC + 1)], 1) for d in range(3)]
    V = (pw[0][:, ms[:, 0]] * pw[1][:, ms[:, 1]] * pw[2][:, ms[:, 2]]) @ co
    ix = np.argsort(np.abs(V))[:12]
    best = (float(abs(V[ix[0]])), _GR[ix[0]])
    f = lambda u: np.prod(u[None, :] ** ms, axis=1) @ co
    for i in ix:
        u = _GR[i].copy()
        for _ in range(40):
            d = f(u)
            gr = np.zeros(3, complex)
            for a in range(3):
                m = ms.copy()
                c = co * m[:, a]
                m[:, a] = np.maximum(m[:, a] - 1, 0)
                gr[a] = np.prod(u[None, :] ** m, axis=1) @ c
            u = np.clip(u - np.linalg.lstsq(np.array([gr.real, gr.imag]), np.array([d.real, d.imag]), rcond=None)[0], -1, 1)
        if abs(f(u)) < best[0]:
            best = (float(abs(f(u))), u)
    return best


def kern_h(wt, st):
    hb, ho, N = CK.h_body(wt)
    one = N + 3 + len(hb)
    return _kern('h_' + wt, list(hb) + [('cst', 1, 0)], list(ho) + [one] * (N - len(ho)), N, tuple(st))


def routes_TH(X, r, p0, H):
    """SINGLE zero: (T2 ratio, H ratio); each < 1 means the route excludes on the whole tube.  Rows F = Nq, 1 - x^3, cB2, EN, N2, 1, 1, 1.
    w = polynomial ~ 1 / Nq: del = |w Nq - 1|;  |mu| <= (S|c_mu| + r1) / (1 - del), |Eq| <= (S|c_E| + r3) / (1 - del), |Bq| >= (|c_B(0)| - S0|c_B| - r2) / (1 + del) (S = sum of the coefficients, S0 without the constant one)
    H ratio = (9 + al) al^3 ep^3 / (be (24 + 9 al)^3);  T2: M = N2 / (1 - x^3), as m5r"""
    N = X.N
    F, _ = X.FJ(X.MC @ r['sc'], np.asarray(p0) + np.asarray(H) * X.U)
    cen = [G7.dy_poly({m: r['sc'][i, l] for i, m in enumerate(X.msC)}) for l in range(N)]
    z = ({}, {})
    Yd = [[z] * N for _ in range(N)]
    pol = lambda co, sg=1: G7.dy_poly({m: sg * co[i] for i, m in enumerate(X.msY)})
    i0 = [tuple(m) for m in X.msY].index((0, 0, 0))
    w = X.PY @ (1 / F[:, 0])
    WV = np.array([[np.prod(nd ** np.array(m)) for m in X.msY] for nd in X.U]) @ w if not hasattr(X, 'MY') else X.MY @ w
    cm, cb, ce, c5 = (X.PY @ (WV * F[:, j]) for j in (1, 2, 3)), None, None, X.PY @ F[:, 4]
    cm, cb, ce = tuple(cm)
    one = G7.dy_poly({(0, 0, 0): 1 + 0j})
    mone = G7.dy_poly({(0, 0, 0): -1 + 0j})
    Yd[0][0], Yd[0][5] = pol(w), mone
    Yd[1][1], Yd[1][5] = pol(w), pol(cm, -1)
    Yd[2][2], Yd[2][5] = pol(w), pol(cb, -1)
    Yd[3][3], Yd[3][5] = pol(w), pol(ce, -1)
    Yd[4][4], Yd[4][5] = one, pol(c5, -1)
    Yd[5][1], Yd[5][5] = one, mone
    pdy = [G7.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]
    d = X.pack(cen, Yd, pdy)
    A, B = X.normA(d), X.normB(d, r['radN'])
    if A is None or B is None:
        return float('inf'), float('inf')
    rad = [r['radN'][b] + r['radN'][N + b] for b in range(N)]
    q = [((A[j] << SD) + sum((B[j * N + b] + ((1 << SD) if b == j else 0)) * rad[b] for b in range(N))) / 2.0 ** (2 * SD) for j in range(6)]
    S = lambda c: float(np.sum(np.abs(c)))
    t2 = hh = float('inf')
    if q[5] < .9:
        t2 = (float(np.sum(np.abs(np.delete(c5.imag, i0)))) + q[4] + (S(c5) + q[4]) * q[5] / (1 - q[5])) / max(abs(c5[i0].imag), 1e-300)
    if q[0] < .9:
        al, ep = (S(cm) + q[1]) / (1 - q[0]), (S(ce) + q[3]) / (1 - q[0])
        be = (abs(cb[i0]) - S(np.delete(cb, i0)) - q[2]) / (1 + q[0])
        if be > 0:
            hh = (9 + al) * al ** 3 * ep ** 3 / (be * (24 + 9 * al) ** 3)
    return t2, hh


def pivots(xa, xb):
    w = [abs(xa[i] - xb[i]) / max(abs(xa[i]), abs(xb[i]), 1e-3) ** .5 for i in range(2, 7)]
    return [2 + int(i) for i in np.argsort(-np.array(w))]


def pair_start(xa, xb, J):
    w = (xa - xb) / 2
    return np.concatenate([(xa + xb) / 2, np.delete(w / w[J], J), [w[J] ** 2]])


def rel(a, b):
    return float(np.max(np.abs(a - b) / np.maximum(np.maximum(np.abs(a), np.abs(b)), 1e-300)))


def follow(K, x, p, p1, jump=.1):
    """the zero of kernel K followed from p to p1 on the straight line; None if lost"""
    p, p1 = np.asarray(p, float), np.asarray(p1, float)
    t, dt, x = 0., .25, np.asarray(x, complex)
    while t < 1 - 1e-14:
        tn = min(1., t + dt)
        y, r = K.zero(p + (p1 - p) * tn, x, 12)
        if np.all(np.isfinite(y)) and r < 1e-8 * max(1., float(np.max(np.abs(y)))) and np.max(np.abs(y - x) / (np.abs(x) + .02 * np.max(np.abs(x)) + 1e-12)) < jump:
            x, t, dt = y, tn, dt * 1.6
        else:
            dt /= 2
            if dt < 1e-6:
                return None
    return x
