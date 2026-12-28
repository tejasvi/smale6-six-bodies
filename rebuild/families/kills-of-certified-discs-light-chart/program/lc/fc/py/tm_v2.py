"""tm_v2.py (maker02, 2026-12-23): Taylor models in 3 normalized variables (degree <= DEG, complex floats, one radius; truncated products and radii by the l1 norm) and numbers with an explicit power of r:  S = r^e * TM.  FEASIBILITY arithmetic: float rounding is not bounded (the exact twin comes later)."""
import numpy as np, itertools, os
DEG = int(os.environ.get('TMDEG', '8')); MON = [m for d in range(DEG + 1) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d]; IX = {m: i for i, m in enumerate(MON)}; N = len(MON); TOT = np.array([sum(m) for m in MON])
_P = [(i, j, IX[tuple(a + b for a, b in zip(MON[i], MON[j]))]) for i in range(N) for j in range(N) if TOT[i] + TOT[j] <= DEG]; PI, PJ, PK = map(np.array, zip(*_P)); CUM = [np.nonzero(TOT <= d)[0] for d in range(DEG + 1)]
AXM = [np.array([i for i, m in enumerate(MON) if m[ax] > 0]) for ax in range(3)]
class Bad(Exception): pass
def l1(c): return float(np.abs(c).sum())
class TM:
    __slots__ = ('c', 'r')
    def __init__(s, c, r=0.): s.c, s.r = c, r
    def __add__(s, o): return TM(s.c + o.c, s.r + o.r)
    def __sub__(s, o): return TM(s.c - o.c, s.r + o.r)
    def __neg__(s): return TM(-s.c, s.r)
    def scale(s, z): return TM(s.c * z, s.r * abs(z))
    def __mul__(s, o):
        a, b = s.c, o.c; w = a[PI] * b[PJ]; c = np.bincount(PK, w.real, N) + 1j * np.bincount(PK, w.imag, N); la, lb = l1(a), l1(b); tr = max(0., la * lb - float((np.abs(a)[PI] * np.abs(b)[PJ]).sum())); return TM(c, s.r * lb + o.r * la + s.r * o.r + tr)
    def norm(s): return l1(s.c) + s.r
    def low(s): return abs(s.c[0]) - l1(s.c[1:]) - s.r
    def inv(s):
        c0 = s.c[0]
        if c0 == 0: raise Bad('inv 0')
        q = np.zeros(N, complex); q[0] = 1 / c0; Q = TM(q); two = one(2.); P = TM(s.c)
        for _ in range(5): Q = TM((Q * (two - P * Q)).c)
        e = one(1.) - P * Q; d = e.norm() + s.r * Q.norm()
        if not d < .9: raise Bad('inv', [float(np.abs(s.c[AXM[a]]).sum()) for a in range(3)])
        return TM(Q.c, Q.norm() * d / (1 - d))
def one(z): c = np.zeros(N, complex); c[0] = z; return TM(c)
def lin(z, h, ax): c = np.zeros(N, complex); c[0] = z; c[IX[tuple(1 if i == ax else 0 for i in range(3))]] = h; return TM(c)
class S:
    """r^e * tm; the class variable RP = list of TMs r^0, r^1, .."""
    __slots__ = ('e', 'v'); RP = None
    def __init__(s, v, e=0): s.v, s.e = v, e
    @staticmethod
    def lift(o): return o if isinstance(o, S) else S(one(complex(o)))
    def _al(s, o):
        e = min(s.e, o.e); a = s.v if s.e == e else s.v * S.RP[s.e - e]; b = o.v if o.e == e else o.v * S.RP[o.e - e]; return a, b, e
    def __add__(s, o): o = S.lift(o); a, b, e = s._al(o); return S(a + b, e)
    __radd__ = __add__
    def __sub__(s, o): o = S.lift(o); a, b, e = s._al(o); return S(a - b, e)
    def __rsub__(s, o): return S.lift(o) - s
    def __neg__(s): return S(-s.v, s.e)
    def __mul__(s, o): return S(s.v * o.v, s.e + o.e) if isinstance(o, S) else S(s.v.scale(complex(o)), s.e)
    __rmul__ = __mul__
    def inv(s): return S(s.v.inv(), -s.e)
    def __truediv__(s, o): return s * o.inv() if isinstance(o, S) else s * (1 / complex(o))
    def __rtruediv__(s, o): return s.inv() * o
    def __pow__(s, n): o = s; k = 1; r = None
    def pw(s, n):
        r = s
        for _ in range(n - 1): r = r * s
        return r
def _pow(s, n): return s.pw(n)
S.__pow__ = _pow
# halving maps: coefficients of f((x + s) / 2) on one axis
from math import comb
HALF = {}
for ax in range(3):
    for sg in (-1, 1):
        T = np.zeros((N, N))
        for j, m in enumerate(MON):
            for a in range(m[ax] + 1): m2 = list(m); m2[ax] = a; T[IX[tuple(m2)], j] += comb(m[ax], a) * sg ** (m[ax] - a) / 2. ** m[ax]
        HALF[ax, sg] = T


# ---- only speed: the product in C (program/fast), the same bits; without the compiled module nothing changes
def _fast_tm():
    import sys
    d = os.environ.get('FAST_MODELS')
    if not d: return False
    sys.path.insert(0, d)
    try: import fast_models as F
    except ImportError: return False
    finally: sys.path.remove(d)
    G = np.zeros((DEG + 1, N)); G[TOT, np.arange(N)] = 1.; F.setup(*(np.ascontiguousarray(a, dtype=np.int64) for a in (PI, PJ, PK)), G, N, DEG, 0); E, C_, ab, f, f64 = np.empty, complex, np.abs, F.mul_l1, np.float64
    def __mul__(s, o): c = E(N, C_); a, b = s.c, o.c; la, lb, t = f(a, b, ab(a), ab(b), c); r, q = s.r, o.r; return TM(c, r * lb + q * la + r * q + max(0., la * lb - t))
    TM.__mul__ = __mul__; return True
_fast_tm()
