"""tra1_mirror.py: the same integers as TRA1/Core.lean, bit for bit (Nat.sub truncates, shiftRight floors, Nat.div floors, x / 0 = 0)."""

def nsub(a, b):
    return a - b if a > b else 0

def ndiv(a, b):
    return a // b if b != 0 else 0

def absN(p, q):
    return nsub(p, q) + nsub(q, p)

def modub(p1, q1, p2, q2):
    x = absN(p1, q1); y = absN(p2, q2); d = nsub(x, y)
    return d + y + ((nsub(x, d) * 425) >> 10) + 1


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
