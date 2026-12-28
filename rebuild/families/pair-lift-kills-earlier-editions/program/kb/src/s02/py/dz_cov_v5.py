""
import math, numpy as np
from fractions import Fraction as Fr
ND = 64; VT = [(round(1024 * math.cos(2 * math.pi * k / ND)), round(1024 * math.sin(2 * math.pi * k / ND))) for k in range(ND)]; VA = np.array(VT, dtype=float); VR, VI = VA[:, 0], VA[:, 1]
mn, mx = np.minimum, np.maximum
def relo(vr, vi, b, n, x): return n(vr * b[0], vr * b[1]) - x(vi * b[2], vi * b[3])
def rehi(vr, vi, b, n, x): return x(vr * b[0], vr * b[1]) - n(vi * b[2], vi * b[3])
def imint(vr, vi, b, n, x): return n(vr * b[2], vr * b[3]) + n(vi * b[0], vi * b[1]), x(vr * b[2], vr * b[3]) + x(vi * b[0], vi * b[1])
def tform(vr, vi, R, sg, n, x, wh):
    """lower bound polynomial of Re v(-sigma^3 + q t^3 (a3 + op t)) as (c0, 0, 0, c3, c4), lam >= 0 (sg = 1) or <= 0 (sg = -1)"""
    s3l, s3h = R['sig'][0] ** 3, R['sig'][1] ** 3; c0 = -x(vr * s3l, vr * s3h); p1, p2 = relo(vr, vi, R['q'], n, x), rehi(vr, vi, R['q'], n, x); r1, r2 = imint(vr, vi, R['q'], n, x); a = R['a3']; ri = x(x(r1 * a[2], r1 * a[3]), x(r2 * a[2], r2 * a[3])); p = p1 if sg == 1 else p2
    ar = wh(p >= 0, a[0], a[1]); o = wh(p >= 0, R['op'][0], R['op'][1]); return [c0, 0 * c0, 0 * c0, p * ar - ri, p * o]
def segv(L, a, b, wh): return sum(wh(c >= 0, c * a ** k, c * b ** k) for k, c in enumerate(L))
def tailv(L, T):
    h = L[4]; ok = h >= 0
    for c in (L[3], L[2], L[1]): h = h * T + c; ok = ok & (h >= 0)
    return ok, h * T + L[0]
def lam(R, t, hi): return (R['a3'][1] + R['op'][1] * t) if hi else (R['a3'][0] + R['op'][0] * t)
class FC:
    """float covers over all directions"""
    def __init__(s, R):
        s.R = {k: tuple(float(z) for z in v) if k != 'P' else [tuple(float(z) for z in w) for w in v] for k, v in R.items() if v is not None}; R = s.R; w = np.where; f = lambda bs: [relo(VR, VI, b, mn, mx) if b is not None else np.zeros(ND) for b in bs]
        s.L = {0: f([(-1., -1., 0., 0.), None, None, R['A3'], R['A4']]), 2: tform(VR, VI, R, 1, mn, mx, w), 3: tform(VR, VI, R, -1, mn, mx, w)}
        if 'P' in R: P = R['P']; ng = lambda b: (-b[1], -b[0], -b[3], -b[2]); s.L[1] = f([ng(P[0]), ng(P[1]), ng(P[2]), P[3], None])
        s.sc = {k: 1e-9 * (sum(np.abs(c) for c in L[:1]) + 1e-300) for k, L in s.L.items()}
    def val(s, k, a, b):
        if k == 2 and lam(s.R, a, False) < 0: return None
        if k == 3 and lam(s.R, b, True) > 0: return None
        if k in (0, 1): a, b = a / s.R['sig'][1], b / s.R['sig'][0]
        return segv(s.L[k], a, b, np.where) - s.sc[k]
    def reach(s, k, a):
        x, y = (a * (1 + 1e-6) if a else 1e-7 * s.R['sig'][0]), max(a * 1e4, 1e6 * s.R['sig'][1], 1e4)
        if k == 3: tm = -s.R['a3'][1] / s.R['op'][1]; y = min(y, tm); 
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
            if k == 3 or (k == 2 and lam(s.R, a, False) < 0): continue
            ok, h = tailv(s.L[k], a / s.R['sig'][1] if k < 2 else a); ok = ok & (h > s.sc[k])
            if ok.any(): yield k, int(np.nonzero(ok)[0][len(np.nonzero(ok)[0]) // 2])
    def cover(s, nmax=40):
        a = 0.; segs = []
        while len(segs) < nmax:
            for k, d in s.tails(a): return segs + [(None, k, d)], a
            best = max(((s.reach(k, a), k) for k in s.L), key=lambda z: z[0][0])
            if best[0][0] <= a * 1.005 or best[0][0] <= 0: return None, a
            segs.append((best[0][0], best[1], best[0][1])); a = best[0][0]
        return None, a
def low1(kd, d, R):
    n, x, wh = min, max, (lambda c, a, b: a if c else b); vr, vi = Fr(VT[d][0]), Fr(VT[d][1]); f = lambda b: relo(vr, vi, b, n, x); Z = Fr(0); ng = lambda b: (-b[1], -b[0], -b[3], -b[2])
    if kd == 0: return [-vr, Z, Z, f(R['A3']), f(R['A4'])]
    if kd == 1: return [f(ng(R['P'][0])), f(ng(R['P'][1])), f(ng(R['P'][2])), f(R['P'][3]), Z]
    return tform(vr, vi, R, 1 if kd == 2 else -1, n, x, wh)
def exact(R, segs):
    """exact cover along the float one (break points moved a little to the left); list of (b, kind, direction) or None"""
    wh = lambda c, a, b: a if c else b; a = Fr(0); out = []
    for b, kd, d in segs:
        L = low1(kd, d, R)
        if b is None:
            T = a / R['sig'][1] if kd < 2 else a
            if kd == 3 or (kd == 2 and lam(R, a, False) < 0): return None
            ok, h = tailv(L, T); return out + [(None, kd, d)] if ok and h > 0 else None
        for sh in (1e-4, 2e-3, 2e-2, .1):
            af = float(a); bf = af + (b - af) * (1 - sh); e = math.frexp(bf)[1]; bF = Fr(int(bf * 2.0 ** (22 - e))) * Fr(2) ** (e - 22)
            if bF <= a: continue
            if (kd == 2 and lam(R, a, False) < 0) or (kd == 3 and lam(R, bF, True) > 0): continue
            x, y = (a / R['sig'][1], bF / R['sig'][0]) if kd < 2 else (a, bF)
            if segv(L, x, y, wh) > 0: break
        else: return None
        out.append((bF, kd, d)); a = bF
    return None
def solve(R, j):
    """row j with rectangles R: ('im',) for label 1 with Im q away from 0, or an exact cover, or (None, first open t)"""
    if j == 0 and (R['q'][2] > 0 or R['q'][3] < 0): return ('im',), 0
    F = FC(R); segs, x = F.cover()
    if segs is None: return None, x
    # greedy again with exact steps: a small loss at every break point can break the next segment, so go on from the exact point
    a = Fr(0); out = []
    for _ in range(60):
        done = False
        for kd, d in F.tails(float(a)):
            r = exact_tail(R, a, kd, d)
            if r: return out + [(None, kd, d)], float(a)
        best = max(((F.reach(k, float(a)), k) for k in F.L), key=lambda z: z[0][0])
        if best[0][0] <= float(a) * 1.002 or best[0][0] <= 0: return None, float(a)
        r = exact_seg(R, a, best[0][0], best[1], best[0][1])
        if r is None: return None, float(a)
        out.append((r, best[1], best[0][1])); a = r
    return None, float(a)
def exact_tail(R, a, kd, d):
    if kd == 3 or (kd == 2 and lam(R, a, False) < 0): return False
    ok, h = tailv(low1(kd, d, R), a / R['sig'][1] if kd < 2 else a); return ok and h > 0
def exact_seg(R, a, b, kd, d):
    wh = lambda c, x, y: x if c else y; L = low1(kd, d, R); af = float(a)
    for sh in (1e-4, 2e-3, 2e-2, .1):
        bf = af + (b - af) * (1 - sh); e = math.frexp(bf)[1]; bF = Fr(int(bf * 2.0 ** (22 - e))) * Fr(2) ** (e - 22)
        if bF <= a or (kd == 2 and lam(R, a, False) < 0) or (kd == 3 and lam(R, bF, True) > 0): continue
        x, y = (a / R['sig'][1], bF / R['sig'][0]) if kd < 2 else (a, bF)
        if segv(L, x, y, wh) > 0: return bF
    return None
