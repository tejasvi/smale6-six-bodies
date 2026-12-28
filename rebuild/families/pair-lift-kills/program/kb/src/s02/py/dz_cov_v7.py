""
import math, numpy as np
from fractions import Fraction as Fr
import dz_cov_v5 as C5
from dz_cov_v5 import relo, rehi, imint, segv, tailv, lam, ND, VT, VR, VI, mn, mx
def tformU(vr, vi, R, sg, n, x, wh):
    S = dict(q=R['Q'], a3=R['a3'], op=R['op'], sig=(0, 0)); L = C5.tform(vr, vi, S, sg, n, x, wh); L[0] = -rehi(vr, vi, R['X'], n, x); return L
def U2(b): return max(b[0] ** 2, b[1] ** 2) + max(b[2] ** 2, b[3] ** 2)
def L2(b): z = lambda l, h: max(0, l, -h); return z(b[0], b[1]) ** 2 + z(b[2], b[3]) ** 2
def lin(p, q, a, b): return (min(p[0] + q[0] * a, p[0] + q[0] * b), max(p[1] + q[1] * a, p[1] + q[1] * b), min(p[2] + q[2] * a, p[2] + q[2] * b), max(p[3] + q[3] * a, p[3] + q[3] * b))
ng = lambda b: (-b[1], -b[0], -b[3], -b[2])
def size(R, k, a, b):
    """kind 5 / 6 on [a, b]"""
    s, h, d = lin(R['a3'], R['op'], a, b), lin(R['H0'], R['H1'], a, b), lin(ng(R['K1']), R['K2'], a, b)
    if k == 5: return L2(R['m5']) * L2(s) * L2(h) ** 3 > b ** 6 * U2(d) ** 3
    return U2(R['m5']) * U2(s) * U2(h) ** 3 < a ** 6 * L2(d) ** 3
def sizeT(R, T):
    """kind 6 for all t >= T: everything over the top power"""
    if T <= 0: return False
    u = lambda b: max(abs(b[0]), abs(b[1])) + max(abs(b[2]), abs(b[3])); l = lambda b: max(b[0], -b[1], b[2], -b[3]); k = l(R['K2']) - u(R['K1']) / T; return k > 0 and u(R['m5']) * (u(R['a3']) / T ** 3 + u(R['op']) / T ** 2) * (u(R['H0']) / T + u(R['H1'])) ** 3 < k ** 3
class FC(C5.FC):
    def __init__(s, R):
        f4 = lambda v: tuple(float(z) for z in v); s.R = {k: f4(v) if k not in ('P', 'D') else [f4(w) for w in v] for k, v in R.items() if v is not None}; w = np.where; f = lambda bs: [relo(VR, VI, b, mn, mx) if b is not None else np.zeros(ND) for b in bs]; s.L = {}
        R = dict(s.R); h = max([abs(z) for k in ('H0', 'H1', 'K1', 'K2') for z in R[k]] + [1e-300]); s.R.update({k: tuple(z / h for z in R[k]) for k in ('H0', 'H1', 'K1', 'K2')}); R = s.R
        if 'q' in R:
            s.L.update({0: f([(-1., -1., 0., 0.), None, None, R['A3'], R['A4']]), 2: C5.tform(VR, VI, R, 1, mn, mx, w), 3: C5.tform(VR, VI, R, -1, mn, mx, w)})
            if 'P' in R: P = R['P']; s.L[1] = f([ng(P[0]), ng(P[1]), ng(P[2]), P[3], None])
        if 'D' in R: q = R['D']; m = max([abs(z) for b_ in q for z in b_] + [1e-300]); q = [tuple(z / m for z in b_) for b_ in q]; s.L[9] = f([ng(q[0]), ng(q[1]), ng(q[2]), None, q[3]])
        if 'Q' in R: s.L.update({7: tformU(VR, VI, R, 1, mn, mx, w), 8: tformU(VR, VI, R, -1, mn, mx, w)})
        s.sc = {k: 1e-9 * (np.abs(L[0]) + 1e-300) for k, L in s.L.items()}; s.ts = R['sig'][1] if 'sig' in R else 1.
    def val(s, k, a, b):
        if k in (2, 7) and lam(s.R, a, False) < 0: return None
        if k in (3, 8) and lam(s.R, b, True) > 0: return None
        if k in (0, 1): a, b = a / s.R['sig'][1], b / s.R['sig'][0]
        return segv(s.L[k], a, b, np.where) - s.sc[k]
    def reach(s, k, a):
        x, y = (a * (1 + 1e-6) if a else 1e-7 * s.ts), max(a * 1e4, 1e6 * s.ts, 1e4)
        if k in (3, 8): y = min(y, -s.R['a3'][1] / max(s.R['op'][1], 1e-300))
        if k in (5, 6):
            if a > 0: y = min(y, a * 3)
            if k == 6 and a <= 0: return a, 0
            x = a * 1.002 if a else 1e-7 * s.ts
            if y <= x or not size(s.R, k, a, x): return a, 0
            for _ in range(30):
                m = math.sqrt(x * y)
                if size(s.R, k, a, m): x = m
                else: y = m
            return x, 0
        if y <= x: return a, 0
        v = s.val(k, a, x)
        if v is None or not (v > 0).any(): return a, 0
        for _ in range(40):
            m = math.sqrt(x * y); v = s.val(k, a, m)
            if v is not None and (v > 0).any(): x = m
            else: y = m
        return x, int(np.argmax(s.val(k, a, x)))
    def tails(s, a):
        for k in s.L:
            if k in (3, 8) or (k in (2, 7) and lam(s.R, a, False) < 0): continue
            ok, h = tailv(s.L[k], a / s.R['sig'][1] if k < 2 else a); ok = ok & (h > s.sc[k]); n = np.nonzero(ok)[0]
            if len(n): yield k, int(n[len(n) // 2])
        if sizeT(s.R, a): yield 6, 0
    def best(s, a): return max(((s.reach(k, a), k) for k in list(s.L) + [5, 6]), key=lambda z: z[0][0])
    def cover(s, nmax=40):
        a = 0.; segs = []
        while len(segs) < nmax:
            for k, d in s.tails(a): return segs + [(None, k, d)], a
            b = s.best(a)
            if b[0][0] <= a * 1.005 or b[0][0] <= 0: return None, a
            segs.append((b[0][0], b[1], b[0][1])); a = b[0][0]
        return None, a
def low9(d, R): vr, vi = Fr(VT[d][0]), Fr(VT[d][1]); f = lambda b: relo(vr, vi, b, min, max); q = R['D']; return [f(ng(q[0])), f(ng(q[1])), f(ng(q[2])), Fr(0), f(q[3])]
def low1(kd, d, R): return C5.low1(kd, d, R) if kd < 4 else low9(d, R) if kd == 9 else tformU(Fr(VT[d][0]), Fr(VT[d][1]), R, 1 if kd == 7 else -1, min, max, lambda c, a, b: a if c else b)
def ok_tail(R, a, kd, d):
    if kd == 6: return sizeT(R, a)
    if kd in (3, 8) or (kd in (2, 7) and lam(R, a, False) < 0): return False
    ok, h = tailv(low1(kd, d, R), a / R['sig'][1] if kd < 2 else a); return ok and h > 0
def ok_seg(R, a, b, kd, d):
    if kd in (5, 6): return (a > 0 or kd == 5) and size(R, kd, a, b)
    if (kd in (2, 7) and lam(R, a, False) < 0) or (kd in (3, 8) and lam(R, b, True) > 0): return False
    x, y = (a / R['sig'][1], b / R['sig'][0]) if kd < 2 else (a, b); return segv(low1(kd, d, R), x, y, lambda c, p, q: p if c else q) > 0
def solve(R, j):
    """exact: ('im',) for label 1 with Im q (Im of Q conj X) away from 0, or the list [(b, kind, direction)] with b = None for the last ray; else (None, first open t)"""
    if j == 0 and 'q' in R and (R['q'][2] > 0 or R['q'][3] < 0): return ('im',), 0
    F = FC(R); segs, x = F.cover()
    if segs is None: return None, x
    a = Fr(0); out = []
    for _ in range(60):
        for kd, d in F.tails(float(a)):
            if ok_tail(R, a, kd, d): return out + [(None, kd, d)], float(a)
        (b, d), kd = F.best(float(a)); af = float(a); r = None
        if b <= af * 1.002 or b <= 0: return None, af
        for sh in (1e-4, 2e-3, 2e-2, .1):
            bf = af + (b - af) * (1 - sh); e = math.frexp(bf)[1]; bF = Fr(int(bf * 2.0 ** (22 - e))) * Fr(2) ** (e - 22)
            if bF > a and ok_seg(R, a, bF, kd, d): r = bF; break
        if r is None: return None, af
        out.append((r, kd, d)); a = r
    return None, float(a)
