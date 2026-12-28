"""Certificates for boxes of three real parameters over which a system of ten equations in ten complex unknowns has one zero near a given one.

The program follows the zero over the box (centre c, half widths h), fits its ten coordinates (degree DC) and the inverse of the
derivative (degree DY) by polynomials in the parameters whose coefficients are integers times 2^-64, and finds radii r with

    A_a 2^64 + sum over b of B_ab r_b  <  r_a 2^64      for every row a.

A (residual of the fitted zero) and B (what is left of the derivative) are natural numbers.  row_norms.c computes them with integers only,
in the same way as the Lean test does.  All other steps are double precision; they only choose the numbers that are tested.
What could give other last digits on another processor stands in digits.py.
"""
import ctypes
import numpy as np
import digits

SD = 64
FIELD = 96
CODE = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
ROOM = 1 << 30
i32 = lambda a: (ctypes.c_int * len(a))(*a)
i64 = lambda a: (ctypes.c_int64 * len(a))(*a)
int128 = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
naturals = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]


def monos_fit(D):
    """monomials in three variables, in the order of the least squares fit"""
    return [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]


def monos_data(D):
    """monomials in three variables, in the order of the Lean data"""
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


def dyadic(v):
    return int(round(v * 2 ** SD))


def dy_poly(coef):
    """rounds a polynomial to coefficients k / 2^64: the integers k of the real and of the imaginary part"""
    re, im = {}, {}
    for t, c in coef.items():
        cr, ci = dyadic(c.real), dyadic(c.imag)
        if cr: re[t] = cr
        if ci: im[t] = ci
    return re, im


def stream(ts, coef):
    """one natural number with a field of 96 bits for every monomial: twice the size, plus one for a negative coefficient"""
    cur = off = 0
    for t in ts:
        v = coef.get(t, 0); mag = abs(v); assert mag < 2 ** (FIELD - 1); cur += ((mag << 1) | (1 if v < 0 else 0)) << off; off += FIELD
    return cur


def inputs(n):
    return [('var', i) for i in range(n)]


def moved(N, r):
    """register r of the equations in the program of the test: its first 2 N + 3 inputs are parameters, unknowns and their errors"""
    return (2 * N + 3 + r if r < N else r - N) if r < N + 3 else 3 * N + 3 + (r - (N + 3))


def moved_step(N, t):
    op = t[0]
    if op in ('var', 'cst', 'cstD'): return t
    if op in ('add', 'sub', 'mul'): return (op, moved(N, t[1]), moved(N, t[2]))
    if op == 'neg': return ('neg', moved(N, t[1]))
    if op == 'kmul': return ('kmul', moved(N, t[1]), t[2], t[3])
    raise ValueError(t)


class Kernel:
    """one chart (its equations as a straight-line program) with one choice of the degrees: DC, DY of the fits, LR, LM of the two parts of the test"""

    def __init__(s, chart, DC, DY, LR, LM, library):
        s.lib = digits.library(library); s.lib.pk2_mem.restype = ctypes.c_void_p; s.lib.pk2_mem.argtypes = [ctypes.c_size_t]; s.mem = s.lib.pk2_mem(ROOM)
        s.DC, s.DY, s.LR, s.LM = DC, DY, LR, LM; s.N = N = chart['unknowns']; s.body = [tuple(t) for t in chart['steps']]; s.outB = chart['rows']
        s.cprog = inputs(N + 3) + s.body
        P = inputs(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [moved_step(N, t) for t in s.body]; out = [moved(N, r) for r in s.outB]
        assert all(t[0] in CODE for t in P); a, b, kr, ki = [], [], [], []
        for t in P:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0)
            a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = i32([CODE[t[0]] for t in P]), i32(a), i32(b), i64(kr), i64(ki), i32(out), len(P)
        assert (DC, DY) == (8, 6) and DC <= LR and DY <= LM; s.msC, s.msY, s.tsC, s.tsY = monos_fit(DC), monos_fit(DY), monos_data(DC), monos_data(DY)
        M = digits.matrices(); s.U, s.PC, s.PY, s.P27, s.Q = (M[n] for n in ('U', 'PC', 'PY', 'P27', 'Q')); s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)])
        s.FJ = digits.Equations(s.cprog, N, s.outB)     # s.FJ(Xb, Pm): values and derivatives at many points

    def newton(s, Xb, Pm, its=30, tol=1e-15):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm); d = digits.solve(J, f); Xb = Xb - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(Xb), 1))): break
            if not np.all(np.isfinite(Xb)): break
        f, J = s.FJ(Xb, Pm); return Xb, np.max(np.abs(f), 1), J

    def zero(s, p, x, its=30):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), its); return x[0], float(r[0])

    def nodes(s, p0, H, x0):
        """the zero at all nodes of the box: two steps, or eight if the two do not agree with the fit through 27 nodes"""
        p0, H = np.array(p0, float), np.array(H, float)
        for n in (2, 8):
            Z = np.tile(x0, (27, 1)); bad = False
            for k in range(1, n + 1):
                Zn, r, _ = s.newton(Z, p0 + H * (k / n) * s.U27, 12, 1e-12)
                if not np.all(np.isfinite(Zn)) or np.max(r) > 1e-6: bad = True; break
                Z = Zn
            if bad: continue
            Z0 = s.Q @ (s.P27 @ Z); A = s.newton(Z0, p0 + H * s.U, 8, 1e-14)
            if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
            e, m = np.max(np.abs(A[0] - Z0)), np.max(np.abs(Z0 - x0))
            if n == 8 or e <= .1 * m + 1e-9: return A
        return None

    def pack(s, cen, Yd, pdy):
        N = s.N; nc = len(s.tsC); has = [1] * 3 + [0] * N + [1] * N; ec = []
        for b in range(3): ec += [pdy[b][0].get(t, 0) for t in s.tsC] + [0] * nc
        ec += [0] * (2 * nc * N)
        for l in range(N): ec += [cen[l][0].get(t, 0) for t in s.tsC] + [cen[l][1].get(t, 0) for t in s.tsC]
        y = []
        for a in range(N):
            for j in range(N): y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return i32(has), int128(ec), int128(y)

    def normA(s, d):
        o = ctypes.create_string_buffer(16 * s.N)
        rc = s.lib.pk2_A(s.LR, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(s.mem), ctypes.c_size_t(ROOM), o); return naturals(o, s.N) if rc == 0 else None

    def normB(s, d, radN):
        o = ctypes.create_string_buffer(16 * s.N * s.N); rad = int128([radN[l] + radN[s.N + l] for l in range(s.N)])
        rc = s.lib.pk2_B(s.LM, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, rad, ctypes.c_void_p(s.mem), ctypes.c_size_t(ROOM), o); return naturals(o, s.N * s.N) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N; w = 0.; ok = all(r > 0 for r in radN); rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * radN[b] for b in range(2 * N)); rhs = radN[a] << SD; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9); rin.append(-(-lhs >> SD))
        return ok, w, rin

    def cell(s, p0, H, x0, facs=(1.3, 1.7), its=5):
        """certificate of the box p0 +- H round the zero x0: parameters, radii, sharper radii, centre polynomials, approximate inverse"""
        N = s.N; xg = np.asarray(x0, complex); x0, r0 = s.zero(p0, xg)
        if not r0 < 1e-9 * max(1., np.max(np.abs(x0)) ** 2) or np.max(np.abs(x0 - xg)) > 1e-3 * max(1., np.max(np.abs(xg))): raise ValueError('no zero at the centre')
        nd = s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): raise ValueError('the zero is lost over the box')
        Z, _, J = nd; Ys = digits.inverse(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]
        Yd = [[dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        if max([0] + [abs(v) for p in cen + [e for r in Yd for e in r] for q in p for v in q.values()]) >> 94: raise ValueError('a number does not fit its field')
        pdy = [dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
        if A is None: raise ValueError('out of the range of row_norms.c')
        Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for it in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: break
                ok, w, rin = s.test(A, B, radN); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = (w, ok, radN, rin)
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                rad = f * digits.solve_real(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None or not best[1]: raise ValueError('the test does not hold')
        w, ok, radN, rin = best; both = lambda q, ts: (stream(ts, q[0]), stream(ts, q[1]))
        return dict(parameters=[sorted(pdy[b][0].items()) for b in range(3)], radii=radN, sharper=rin, worst=w, centre=[both(cen[l], s.tsC) for l in range(N)], inverse=[[both(Yd[a][j], s.tsY) for j in range(N)] for a in range(N)])
