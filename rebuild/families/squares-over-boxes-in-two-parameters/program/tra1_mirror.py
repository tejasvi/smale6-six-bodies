"""tra1_mirror.py: the same integers as TRA1/Core.lean, bit for bit (Nat.sub truncates, shiftRight floors, Nat.div floors, x / 0 = 0)."""
import sys

def nsub(a, b):
    return a - b if a > b else 0

def ndiv(a, b):
    return a // b if b != 0 else 0

def absN(p, q):
    return nsub(p, q) + nsub(q, p)

def modub(p1, q1, p2, q2):
    x = absN(p1, q1); y = absN(p2, q2); d = nsub(x, y)
    return d + y + ((nsub(x, d) * 425) >> 10) + 1


def cb_neg(a):
    if a is None: return None
    ap, aq, bp, bq, ar = a
    return (aq, ap, bq, bp, ar)


def cb_up(a):
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    return modub(ap, aq, bp, bq) + ar

def cb_lo2(a):
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq); X = ax * ax + ay * ay
    if not (ar * ar < X): return 0
    return nsub(X + ar * ar, 2 * ar * modub(ap, aq, bp, bq))

def cb_nz(a):
    if a is None: return False
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq)
    return ar * ar < ax * ax + ay * ay

def cb_imNz(a):
    if a is None: return False
    return a[4] < absN(a[2], a[3])

def cb_reNeg(a):
    if a is None: return False
    return a[0] + a[4] < a[1]

def cb_notNonnegReal(a):
    return cb_imNz(a) or cb_reNeg(a)


def npow(o, x, k):
    if k == 0: return o.cst(False, 1)
    if k == 1: return x
    return o.mul(x, npow(o, x, k - 1))

class E3Ops:  # elements are 3-tuples
    def __init__(s, o, rho): s.o = o; s.rho = rho
    def add(s, x, y): o = s.o; return (o.add(x[0], y[0]), o.add(x[1], y[1]), o.add(x[2], y[2]))
    def sub(s, x, y): o = s.o; return (o.sub(x[0], y[0]), o.sub(x[1], y[1]), o.sub(x[2], y[2]))
    def mul(s, x, y):
        o = s.o; r = s.rho
        return (o.add(o.mul(x[0], y[0]), o.mul(r, o.add(o.mul(x[1], y[2]), o.mul(x[2], y[1])))),
                o.add(o.add(o.mul(x[0], y[1]), o.mul(x[1], y[0])), o.mul(r, o.mul(x[2], y[2]))),
                o.add(o.add(o.mul(x[0], y[2]), o.mul(x[1], y[1])), o.mul(x[2], y[0])))
    def neg(s, x): o = s.o; return (o.neg(x[0]), o.neg(x[1]), o.neg(x[2]))
    def cst(s, b, n): o = s.o; return (o.cst(b, n), o.cst(False, 0), o.cst(False, 0))

def e3_sc(o, a): return (a, o.cst(False, 0), o.cst(False, 0))
def e3_gen(o): return (o.cst(False, 0), o.cst(False, 1), o.cst(False, 0))
def e3_norm(o, rho, x):
    return o.sub(o.add(o.add(npow(o, x[0], 3), o.mul(rho, npow(o, x[1], 3))), o.mul(npow(o, rho, 2), npow(o, x[2], 3))),
                 o.mul(o.cst(False, 3), o.mul(rho, o.mul(x[0], o.mul(x[1], x[2])))))

BOT = 'bot'
class DTOps:  # elements: BOT or (d, t)
    def __init__(s, o): s.o = o
    def add(s, x, y):
        if x == BOT: return y
        if y == BOT: return x
        d, t = x; e, u = y
        if d <= e and e <= d: return (d, s.o.add(t, u))
        if d <= e: return (e, u)
        return (d, t)
    def sub(s, x, y):
        if x == BOT and y == BOT: return BOT
        if x == BOT: return (y[0], s.o.neg(y[1]))
        if y == BOT: return x
        d, t = x; e, u = y
        if d <= e and e <= d: return (d, s.o.sub(t, u))
        if d <= e: return (e, s.o.neg(u))
        return (d, t)
    def mul(s, x, y):
        if x == BOT or y == BOT: return BOT
        return (x[0] + y[0], s.o.mul(x[1], y[1]))
    def neg(s, x):
        if x == BOT: return BOT
        return (x[0], s.o.neg(x[1]))
    def cst(s, b, n):
        if n == 0: return BOT
        return (0, s.o.cst(b, n))


# ---------- expressions ----------
class E:
    def __init__(s, t): s.t = t
    def __add__(s, o): return E(('add', s.t, lift(o).t))
    def __radd__(s, o): return E(('add', lift(o).t, s.t))
    def __sub__(s, o): return E(('sub', s.t, lift(o).t))
    def __rsub__(s, o): return E(('sub', lift(o).t, s.t))
    def __mul__(s, o): return E(('mul', s.t, lift(o).t))
    def __rmul__(s, o): return E(('mul', lift(o).t, s.t))
    def __neg__(s): return E(('neg', s.t))
    def __pow__(s, k): return E(('pow', s.t, int(k)))

def lift(x):
    if isinstance(x, E): return x
    n = int(x)
    return E(('cst', n < 0, abs(n)))

def V(i): return E(('var', i))

def ev(o, env, d, t):
    k = t[0]
    if k == 'var': return env[t[1]] if t[1] < len(env) else d
    if k == 'cst': return o.cst(t[1], t[2])
    if k == 'add': return o.add(ev(o, env, d, t[1]), ev(o, env, d, t[2]))
    if k == 'sub': return o.sub(ev(o, env, d, t[1]), ev(o, env, d, t[2]))
    if k == 'mul': return o.mul(ev(o, env, d, t[1]), ev(o, env, d, t[2]))
    if k == 'neg': return o.neg(ev(o, env, d, t[1]))
    if k == 'pow': return npow(o, ev(o, env, d, t[1]), t[2])
    raise ValueError(k)

def lean_ex(t):
    k = t[0]
    if k == 'var': return '(.var %d)' % t[1]
    if k == 'cst': return '(.cst %s %d)' % ('true' if t[1] else 'false', t[2])
    if k in ('add', 'sub', 'mul'): return '(.%s %s %s)' % (k, lean_ex(t[1]), lean_ex(t[2]))
    if k == 'neg': return '(.neg %s)' % lean_ex(t[1])
    if k == 'pow': return '(.pow %s %d)' % (lean_ex(t[1]), t[2])
    raise ValueError(k)


def distInf(c, d):
    x = absN(c[0] + d[1], c[1] + d[0]); y = absN(c[2] + d[3], c[3] + d[2])
    return nsub(x, y) + y


def isqrt_ceil(n):
    import math
    r = math.isqrt(n)
    return r if r * r == n else r + 1


# ---------- conversions ----------
def to_fx(x, P):
    """exact rational/mpf -> nearest integer at scale 2^P (returns signed int)."""
    import mpmath as mp
    return int(mp.nint(mp.mpf(x) * mp.mpf(2) ** P))

def pt_of(z, P):
    import mpmath as mp
    re = to_fx(mp.re(z), P); im = to_fx(mp.im(z), P)
    return (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0))


# ---------- exact points and first-order Taylor models (T1) ----------
# Pt = (rp, rq, ip, iq); T1 = (c : Pt, l : list of Pt, e : Nat); value at deviations D (|D_i| <= ds_i / 2^P):
#   |v - (c + sum_i l_i D_i)| <= e / 2^P   (all values / 2^P)
def pt_add(a, b):
    rp = a[0] + b[0]; rq = a[1] + b[1]; ip = a[2] + b[2]; iq = a[3] + b[3]
    return (nsub(rp, rq), nsub(rq, rp), nsub(ip, iq), nsub(iq, ip))

def pt_neg(a): return (a[1], a[0], a[3], a[2])

def pt_mul(P, a, b):
    ap, aq, bp, bq = a; cp, cq, dp, dq = b
    rp = ap * cp + aq * cq + (bp * dq + bq * dp)
    rq = ap * cq + aq * cp + (bp * dp + bq * dq)
    ip = ap * dp + aq * dq + (bp * cp + bq * cq)
    iq = ap * dq + aq * dp + (bp * cq + bq * cp)
    rp_ = rp >> P; rq_ = rq >> P; ip_ = ip >> P; iq_ = iq >> P
    return (nsub(rp_, rq_), nsub(rq_, rp_), nsub(ip_, iq_), nsub(iq_, ip_))

def pt_mod(a): return modub(a[0], a[1], a[2], a[3])

def pt_inv(P, a):
    x = nsub(a[0], a[1]); x_ = nsub(a[1], a[0]); y = nsub(a[2], a[3]); y_ = nsub(a[3], a[2])
    ax = x + x_; ay = y + y_; X = ax * ax + ay * ay
    S = 1 << (P + P)
    return (ndiv(S * x, X), ndiv(S * x_, X), ndiv(S * y_, X), ndiv(S * y, X))

PT0 = (0, 0, 0, 0)


