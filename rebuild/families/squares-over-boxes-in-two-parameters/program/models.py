"""models.py: whole-number Taylor models with 64 binary digits, products, inverses and values; the same integers as in Lean."""
import sys, os, math, time
G = TK = mp = None
from fractions import Fraction


def setup(P=256, K=6):
    global G, TK, mp, cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg
    import mpmath as mp_; import boxes_base as G_
    mp = mp_; G = G_; TK = G.TK
    from tra1_mirror import cb_up as a, cb_lo2 as b, cb_nz as c, cb_imNz as d, cb_reNeg as e
    cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg = a, b, c, d, e
    mp.mp.dps = int(P * 0.30103) + 35
    G.P = P; G.ONE = 1 << P; G.TWO_P = mp.mpf(2) ** P; G.W1C = mp.exp(2j * mp.pi / 3); G.SQRT3_HALF = math.isqrt(3 << (2 * (P - 1)))
    if K != G.K or True:
        G.K = K; G.M.KC = K; G.NGRID = K + 3; G.CHEB = [mp.cos((2 * i + 1) * mp.pi / (2 * G.NGRID)) for i in range(G.NGRID)]
        if G.NGRID % 2 == 1: G.CHEB[G.NGRID // 2] = mp.mpf(0)
        G.GRID = sorted([(u, v) for u in G.CHEB for v in G.CHEB], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1]))
        G.MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
        A = mp.matrix([[u ** a * v ** b for a, b in G.MONO] for u, v in G.GRID]); G._A = A; G.PINV = (A.T * A) ** -1 * A.T
    return G


noE = lambda f: (f[0], f[1], 0)
def ptv(a): return mp.mpc(a[0] - a[1], a[2] - a[3]) / G.TWO_P


# ---------------------------------------------------------------- mirrors of the Lean checkers
class Ops:
    def __init__(s, Kv, D): s.K, s.D = Kv, D
    def mul(s, a, b): return TK.tk_mul(G.P, s.K, s.D, a, b)
    def sq(s, a): return TK.tk_mul(G.P, s.K, s.D, a, a)
    def cu(s, a): return TK.tk_mul(G.P, s.K, s.D, a, TK.tk_mul(G.P, s.K, s.D, a, a))
add = lambda a, b: TK.tk_add(a, b)
sub = lambda a, b: TK.tk_sub(a, b)
neg = lambda a: TK.tk_neg(a)
cst = lambda n: TK.tk_cst(G.P, False, n)


def _mpxy(d, k, m):
    while k > 0: m = G.cdivP(G.P, m * d); k -= 1
    return m
def _hrad(dx, dy, d, A):
    if not A: return 0
    a = A[0]; u = cb_up((a[0], a[1], a[2], a[3], 0))
    if d == 0: return u
    return _mpxy(dx, d, u) + G.cdivP(G.P, _hrad(dx, dy, d - 1, A[1:]) * dy)
def to_xy(D, f):
    c = TK.cen(f)
    if f[1]: r = TK.cbRad(G.P, D, f)
    else: r = sum(_hrad(D[0], D[1], 1 + i, A) for i, A in enumerate(f[0][1:] if f[0] else [])) + f[2]
    return (c[0], c[1], c[2], c[3], r)
up = lambda D, f: cb_up(to_xy(D, f))
lo2 = lambda D, f: cb_lo2(to_xy(D, f))
tcb = lambda D, f: TK.tk_toCB(G.P, D, f)


class order:
    """with order(K): the globals of the number kit are those of Taylor order K; restored at the end (the emitter keeps its own order)"""
    NM = ("K", "NGRID", "CHEB", "GRID", "MONO", "_A", "PINV"); keep = {}
    def __init__(s, K): s.K = K
    def __enter__(s):
        s.old = {n: getattr(G, n) for n in order.NM if hasattr(G, n)}; s.kc = G.M.KC; K = s.K
        if K not in order.keep:
            n = K + 3; ch = [mp.cos((2 * i + 1) * mp.pi / (2 * n)) for i in range(n)]
            if n % 2 == 1: ch[n // 2] = mp.mpf(0)
            gr = sorted([(u, v) for u in ch for v in ch], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1])); mo = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
            A = mp.matrix([[u ** a * v ** b for a, b in mo] for u, v in gr]); order.keep[K] = dict(K=K, NGRID=n, CHEB=ch, GRID=gr, MONO=mo, _A=A, PINV=(A.T * A) ** -1 * A.T)
        for n, v in order.keep[K].items(): setattr(G, n, v)
        G.M.KC = K; return s
    def __exit__(s, *a):
        for n, v in s.old.items(): setattr(G, n, v)
        G.M.KC = s.kc


# ---------------------------------------------------------------- Lean text
def fpt(a):
    rp, rq, ip, iq = a
    if rq == 0 and iq == 0: return "(p00 %d %d)" % (rp, ip)
    if rq == 0 and ip == 0: return "(p01 %d %d)" % (rp, iq)
    if rp == 0 and iq == 0: return "(p10 %d %d)" % (rq, ip)
    if rp == 0 and ip == 0: return "(p11 %d %d)" % (rq, iq)
    return "(Pt.mk %d %d %d %d)" % (rp, rq, ip, iq)


