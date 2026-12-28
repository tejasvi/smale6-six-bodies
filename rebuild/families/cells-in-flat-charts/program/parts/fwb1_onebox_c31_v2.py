#!/usr/bin/env python3
"""before: outer radius 3 times the rounding, about 1e-11 beside a double zero, which only the slow exact form of the check takes) and the list of half widths by SMALLE. Old header: half width 2^-52 and 2^-48 first: beside an escape surface S(i;j,k) a finite zero moves by 1e5 to 1e6 per unit of the mass parameter, a box of 2^-44 is wider than the tubes it shall fit into; lines, Helper) with FINER small boxes round a zero at a parameter point.
Why: Helper.box of v1 fits the centre polynomials through nodes solved in double precision; next to a nearly double zero every coefficient carries an error of about 1e-12, so the inner radius cannot fall
below 3e-12, whatever the half width (tested 2^-26 .. 2^-50), and the comparison of a box with two zeros with two small one-zero boxes fails ("best with points 0.82, best with small boxes -0.70").
Here: half width 2^-44 (else 2^-40, 2^-36); the zero at the point by Newton in fixed-point integers (2^-220, inverse Jacobian in double as the corrector), centre = that zero (rounded to 2^-64) + its linear
term (implicit derivative), inverse = the constant matrix; then the kernel's own EXACT integer test (normA, normB, test of pk2fast_v3, the same integers as the Lean twin) gives the radii.  When a finer box
is not possible: the box of v1.  Lean checks every certificate in full, nothing here is trusted."""
from fractions import Fraction
from fwb1_onebox_v1 import *
import fwb1_onebox_v1 as _V1, os as _os
WIDER = [tuple(float(v) for v in q.split(":")) for q in _os.environ.get("SMALLWIDER", "64:12,32:6,16:3,8:2").split(",") if q]   # tried in this order; SMALLWIDER= (empty): the boxes as before
SMALLE = tuple(int(v) for v in _os.environ.get("SMALLE", "52,48,44,40,36").split(","))
S_ = 220; ONE = 1 << S_
class FP:   # complex fixed point, scale 2^-220
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a, s.b = a, b
    @staticmethod
    def of(x): return x if isinstance(x, FP) else FP(int(x) * ONE) if isinstance(x, int) else FP(int(Fraction(float(complex(x).real)) * ONE), int(Fraction(float(complex(x).imag)) * ONE))
    def __add__(s, o): o = FP.of(o); return FP(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = FP.of(o); return FP(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return FP.of(o) - s
    def __neg__(s): return FP(-s.a, -s.b)
    def __mul__(s, o):
        if isinstance(o, int): return FP(s.a * o, s.b * o)
        o = FP.of(o); return FP((s.a * o.a - s.b * o.b) >> S_, (s.a * o.b + s.b * o.a) >> S_)
    __rmul__ = __mul__
    def c(s): return complex(s.a / ONE, s.b / ONE)
def cell_fine(K, p0, H, x, facs=(3., 1.7), its=5):
    import numpy as np, pk2fast_v3 as V
    N = K.N; SD, G, XT = V.SD, V.G, V.XT; x0, r0 = K.zero(p0, x, 40)
    if not r0 < 1e-9: return None
    _, J = K.FJ(x0[None], np.array([p0], float)); Ji = np.linalg.inv(J[0]); z = [FP.of(complex(v)) for v in x0]; p = [FP(int(Fraction(float(v)) * ONE)) for v in p0]; last = 9.
    for _ in range(40):
        F = K.RM.rows(z, p); dz = -Ji @ np.array([q.c() if isinstance(q, FP) else complex(q) for q in F]); m = float(np.max(np.abs(dz)))
        if not np.isfinite(m) or m > 1e-6: return None
        z = [q + FP.of(complex(d)) for q, d in zip(z, dz)]
        if m < 2. ** -100: break
        if m > .5 * last and m < 1e-25: break
        last = m
    else: return None
    F0 = K.RM.rows(z, p); st_ = ONE >> 90; Dp = []
    for b in range(3):
        q = list(p); q[b] = FP(p[b].a + st_); F1 = K.RM.rows(z, q); Dp.append(-Ji @ np.array([(u - v).c() * 2. ** 90 for u, v in zip(F1, F0)]))
    R64 = lambda a: (a + (1 << (S_ - 65))) >> (S_ - 64); e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; cen = []
    for l in range(N):
        re, im = {(0, 0, 0): R64(z[l].a)}, {(0, 0, 0): R64(z[l].b)}
        for b in range(3): t = Dp[b][l] * H[b]; re[e[b]] = int(round(t.real * 2. ** 64)); im[e[b]] = int(round(t.imag * 2. ** 64))
        cen.append((re, im))
    Yd = [[G.dy_poly({(0, 0, 0): complex(Ji[a, j])}) for j in range(N)] for a in range(N)]; pdy = [G.dy_poly({(0, 0, 0): complex(p0[b]), e[b]: complex(H[b])}) for b in range(3)]; d = K.pack(cen, Yd, pdy); A = K.normA(d)
    if A is None: return None
    Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None
    for f in facs:
        rad = 1.2 * f * Af + 1e-18
        for it in range(its):
            radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = K.normB(d, radN)
            if B is None: break
            ok, w, rin = K.test(A, B, radN); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
            if best is None or w < best[0]: best = (w, ok, radN, rin)
            if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
            rad = f * np.linalg.solve(np.eye(2 * N) - Bf, Af)
        if best and best[1]: break
    if best is None or not best[1]: return None
    wide = []
    for lam, mu in WIDER:   # the same centre and inverse prove the zero alone in a wider tube: outer radii times lam, inner radii times mu (never below the exact test); the generator takes the widest one that still fits its comparison (function wider)
        radN = [int(lam * v) for v in best[2]]; B = K.normB(d, radN)
        if B is None: continue
        ok, w, rin = K.test(A, B, radN); rin = [max(int(r), int(mu * v)) for r, v in zip(rin, best[3])]
        if ok and all(3 * r < 2 * R for r, R in zip(rin, radN)): wide.append((radN, rin))
    st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
    return dict(C=dict(radN=best[2], rinN=best[3], cen_st=[[st(cen[l], K.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], K.tsY)] for j in range(N)] for a in range(N)]), worst=float(best[0]), x=[q.c() for q in z], wide=wide)
class Helper(_V1.Helper):
    def box(s, P, x, e=None):
        np = s.np; c = np.array([float(Fraction(int(v), 1 << 64)) for v in P])
        for ee in (SMALLE if e is None else (e,)):
            h = np.array([2. ** -ee] * 3); ci = [int(Fraction(float(v)) * (1 << 64)) for v in c]; hi = [int(Fraction(float(v)) * (1 << 64)) for v in h]
            if not all(abs(int(p) - a) <= b for p, a, b in zip(P, ci, hi)): continue
            g = cell_fine(s.K, c, h, np.array(x, complex))
            if g is None or np.max(np.abs(np.array(g['x']) - np.array(x)) / np.maximum(np.abs(np.array(g['x'])), 1e-2)) > 1e-4: continue
            return dict(C=g['C'], c=ci, h=hi, worst=g['worst'], wide=[dict(g['C'], radN=R, rinN=r) for R, r in g['wide']])
        return _V1.Helper.box(s, P, x)
