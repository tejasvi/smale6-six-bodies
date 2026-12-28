"""boxes_base.py: the same integers as the Lean functions of C41PfaffOps_v1 (Taylor models, certified inverse, cube root and square root)."""
import os, sys, math, time, json
import mpmath as mp
import tk_mirror as TK
import tk6_mirror as M
from tra1_mirror import cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg, cb_notNonnegReal, cb_neg
from tra2_mirror import cdivP

def distInf(a, b):
    return max(abs((a[0] - a[1]) - (b[0] - b[1])), abs((a[2] - a[3]) - (b[2] - b[3])))

mp.mp.dps = 80
P = 128
K = 6
Kd = 2
M.KC = K
TWO_P = mp.mpf(2) ** P
ONE = 1 << P
W1C = mp.exp(2j * mp.pi / 3)
SQRT3_HALF = math.isqrt(3 << (2 * (P - 1)))

assert SQRT3_HALF * SQRT3_HALF <= (3 << (2 * (P - 1))) < (SQRT3_HALF + 1) ** 2

def fx(x):
    return int(mp.nint(mp.mpf(x) * TWO_P))

def ptc(z):
    z = mp.mpc(z)
    a = fx(mp.re(z))
    b = fx(mp.im(z))
    return (max(a, 0), max(-a, 0), max(b, 0), max(-b, 0))

def ptr(x):
    a = fx(mp.mpf(x))
    return (max(a, 0), max(-a, 0), 0, 0)


def pt_conj(a):
    return (a[0], a[1], a[3], a[2])

def pt_re(a):
    return (a[0], a[1], 0, 0)


def tk_re(f):
    return ([[pt_re(a) for a in row] for row in f[0]], [pt_re(a) for a in f[1]], f[2])


def tk_varX():
    return ([[(0, 0, 0, 0)], [(1 << P, 0, 0, 0), (0, 0, 0, 0)]], [], 0)

def tk_varY():
    return ([[(0, 0, 0, 0)], [(0, 0, 0, 0), (1 << P, 0, 0, 0)]], [], 0)

def tk_omg():
    return ([[(0, 1 << (P - 1), SQRT3_HALF, 0)]], [], 1)

def tk_omg2():
    return ([[(0, 1 << (P - 1), 0, SQRT3_HALF)]], [], 1)

def drop_order(Kout, D, f):
    k1 = Kout + 1
    ns = TK.norms(P, D, f)
    return (f[0][:k1], f[1], f[2] + sum(ns[k1:]))

def tk_sq(Kv, D, f):
    return TK.tk_mul(P, Kv, D, f, f)

def tk_cube(Kv, D, f):
    return TK.tk_mul(P, Kv, D, f, TK.tk_mul(P, Kv, D, f, f))


# Exact mirrors of certInv, certCbrt, certRsqrt in C41PfaffOps_v1.lean!
def cert_inv(Kv, D, g, cand):
    c = TK.noE(cand)
    dm = TK.tk_sub(TK.tk_cst(P, False, 1), TK.tk_mul(P, Kv, D, g, c))
    d = cb_up(TK.tk_toCB(P, D, dm))
    if not (d < ONE):
        return None
    rad = (cb_up(TK.tk_toCB(P, D, c)) * d) // (ONE - d) + 1
    return (c[0], c[1], rad)

def cert_cbrt(Kv, D, g, cand):
    c = TK.noE(cand)
    res = TK.tk_sub(g, tk_cube(Kv, D, c))
    rRes = cb_up(TK.tk_toCB(P, D, res))
    cLo2 = cb_lo2(TK.tk_toCB(P, D, c))
    if not (0 < cLo2):
        return None
    rad = ((rRes << (P + P)) // cLo2) + 1
    if not (64 * rad * rad < cLo2):
        return None
    return (c[0], c[1], rad)


# Candidate builders (pure polynomial, e = 0)
def make_inv_cand(Kv, D, g):
    return TK.noE(TK.invCand(P, Kv, D, g))

def make_cbrt_cand(Kv, g, u0, real_only=False):
    D0 = (0, 0, [])
    u = TK.tk_ofPt(ptr(mp.re(u0)) if real_only else ptc(u0))
    # Newton: u <- u - (u^3 - g)/(3 u^2) = (2 u + g / u^2) / 3
    inv3 = TK.tk_ofPt(ptr(mp.mpf(1) / 3))
    c2 = TK.tk_cst(P, False, 2)
    for _ in range(5):
        u2 = TK.noE(tk_sq(Kv, D0, u))
        iu2 = TK.noE(TK.invCand(P, Kv, D0, u2))
        num = TK.tk_add(TK.tk_mul(P, Kv, D0, c2, u), TK.tk_mul(P, Kv, D0, g, iu2))
        u = TK.noE(TK.tk_mul(P, Kv, D0, inv3, num))
        if real_only:
            u = tk_re(u)
    return u


# Chebyshev grid for fitting moving root sC(X, Y)
NGRID = K + 3
CHEB = [mp.cos((2 * i + 1) * mp.pi / (2 * NGRID)) for i in range(NGRID)]
if NGRID % 2 == 1:
    CHEB[NGRID // 2] = mp.mpf(0)
GRID = sorted([(u, v) for u in CHEB for v in CHEB], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1]))
MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
_A = mp.matrix([[u ** a * v ** b for a, b in MONO] for u, v in GRID])
PINV = (_A.T * _A) ** -1 * _A.T


