#
#
# Every function reproduces the Lean definition bit for bit (Nat.sub truncates, shiftRight floors, Nat.div floors, x/0 = 0).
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

ZERO = None  # CB.zero; a ball is a tuple (rp, rq, ip, iq, r)

def cb_add(a, b):
    if a is None: return b
    if b is None: return a
    ap, aq, bp, bq, ar = a; cp, cq, dp, dq, cr = b
    rp = ap + cp; rq = aq + cq; ip = bp + dp; iq = bq + dq
    return (nsub(rp, rq), nsub(rq, rp), nsub(ip, iq), nsub(iq, ip), ar + cr)

def cb_neg(a):
    if a is None: return None
    ap, aq, bp, bq, ar = a
    return (aq, ap, bq, bp, ar)

def cb_sub(a, b):
    return cb_add(a, cb_neg(b))

def cb_conj(a):
    if a is None: return None
    ap, aq, bp, bq, ar = a
    return (ap, aq, bq, bp, ar)

def cb_mul(P, a, b):
    if a is None or b is None: return None
    ap, aq, bp, bq, ar = a; cp, cq, dp, dq, cr = b
    rp = ap * cp + aq * cq + (bp * dq + bq * dp)
    rq = ap * cq + aq * cp + (bp * dp + bq * dq)
    ip = ap * dp + aq * dq + (bp * cp + bq * cq)
    iq = ap * dq + aq * dp + (bp * cq + bq * cp)
    rp_ = rp >> P; rq_ = rq >> P; ip_ = ip >> P; iq_ = iq >> P
    e = modub(ap, aq, bp, bq) * cr + modub(cp, cq, dp, dq) * ar + ar * cr
    return (nsub(rp_, rq_), nsub(rq_, rp_), nsub(ip_, iq_), nsub(iq_, ip_), (e >> P) + 3)

def cb_cst(P, b, n):
    if n == 0: return None
    v = n << P
    return (0, v, 0, 0, 0) if b else (v, 0, 0, 0, 0)

def cb_inv(P, a):
    if a is None: return None
    ap, aq, bp, bq, ar = a
    x = nsub(ap, aq); x_ = nsub(aq, ap); y = nsub(bp, bq); y_ = nsub(bq, bp)
    ax = x + x_; ay = y + y_
    X = ax * ax + ay * ay
    rU = ar * modub(ap, aq, bp, bq)
    if not (rU < X): return None
    S = 1 << (P + P)
    return (ndiv(S * x, X), ndiv(S * x_, X), ndiv(S * y_, X), ndiv(S * y, X), ndiv(ar * S, nsub(X, rU)) + 3)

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

# ---------- operation records ----------
class CBOps:
    def __init__(s, P): s.P = P
    def add(s, a, b): return cb_add(a, b)
    def sub(s, a, b): return cb_sub(a, b)
    def mul(s, a, b): return cb_mul(s.P, a, b)
    def neg(s, a): return cb_neg(a)
    def cst(s, b, n): return cb_cst(s.P, b, n)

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

class SSOps:  # elements (v, s)
    def __init__(s, o): s.o = o
    def add(s, x, y): o = s.o; return (o.add(x[0], y[0]), o.add(x[1], y[1]))
    def sub(s, x, y): o = s.o; return (o.sub(x[0], y[0]), o.sub(x[1], y[1]))
    def mul(s, x, y): o = s.o; return (o.mul(x[0], y[0]), o.add(o.mul(x[0], y[1]), o.mul(y[0], x[1])))
    def neg(s, x): o = s.o; return (o.neg(x[0]), o.neg(x[1]))
    def cst(s, b, n): o = s.o; return (o.cst(b, n), o.cst(False, 0))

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

# ---------- Weierstrass check ----------
def dist2(c, d):
    x = absN(c[0] + d[1], c[1] + d[0]); y = absN(c[2] + d[3], c[3] + d[2])
    return x * x + y * y

def distInf(c, d):
    x = absN(c[0] + d[1], c[1] + d[0]); y = absN(c[2] + d[3], c[3] + d[2])
    return nsub(x, y) + y

def w_inner(P, ck, nomk, allp, oms, k):
    D = 1 << (P + P); sg = 0; sep = True; dis = True
    for idx, (c, o) in enumerate(zip(allp, oms)):
        if idx == k: continue
        di = distInf(ck, c)
        D = (D * dist2(ck, c)) >> (P + P)
        sg = sg + ndiv(o << P, nsub(di, nomk)) + 1
        sep = sep and (nomk < di); dis = dis and (0 < di)
    return D, sg, sep, dis

def wcheck(P, T, nodes, vals, oms, rads, verbose=False):
    Tlo2 = cb_lo2(T)
    if not (0 < Tlo2): return False
    n = len(nodes)
    if not (len(vals) == n and len(oms) == n and len(rads) == n): return False
    for k in range(n):
        ok = oms[k]; rk = rads[k]; nomk = n * ok
        D, sg, sep, dis = w_inner(P, nodes[k], nomk, nodes, oms, k)
        vu = cb_up(vals[k]); one = 1 << P
        a = dis and ((vu * vu) << (4 * P)) <= ok * ok * Tlo2 * D
        b = (nomk <= rk) or (sep and sg < one and (ok << P) <= rk * nsub(one, sg))
        if not (a and b):
            if verbose: print('wcheck fail k', k, 'dis', dis, 'a', a, 'b', b, file=sys.stderr)
            return False
    return True

def isqrt_ceil(n):
    import math
    r = math.isqrt(n)
    return r if r * r == n else r + 1

def w_claims(P, T, nodes, vals, slack=1.0001):
    """compute claims om_k (smallest Nat passing (a)) and rads r_k (refined if possible, else n om_k)."""
    Tlo2 = cb_lo2(T); n = len(nodes); oms = []
    for k in range(n):
        D, _, _, _ = w_inner(P, nodes[k], 0, nodes, [0] * n, k)
        vu = cb_up(vals[k])
        num = (vu * vu) << (4 * P); den = Tlo2 * D
        if den == 0: return None, None
        # smallest om with om^2 * den >= num
        om = isqrt_ceil(-(-num // den)) if num > 0 else 0
        while om * om * den < num: om += 1
        oms.append(om)
    rads = []
    for k in range(n):
        nomk = n * oms[k]
        D, sg, sep, dis = w_inner(P, nodes[k], nomk, nodes, oms, k)
        one = 1 << P
        if sep and sg < one:
            rk = -(-(oms[k] << P) // (one - sg))
            rk = min(rk, nomk)
        else:
            rk = nomk
        rads.append(rk)
    return oms, rads

# ---------- conversions ----------
def to_fx(x, P):
    """exact rational/mpf -> nearest integer at scale 2^P (returns signed int)."""
    import mpmath as mp
    return int(mp.nint(mp.mpf(x) * mp.mpf(2) ** P))

def pt_of(z, P):
    import mpmath as mp
    re = to_fx(mp.re(z), P); im = to_fx(mp.im(z), P)
    return (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0))

def cb_of_pt(c): return (c[0], c[1], c[2], c[3], 0)

def cb_of_interval(lo, hi):
    """real interval [lo, hi] (signed ints at scale 2^P) -> ball."""
    c2 = lo + hi; c = c2 >> 1  # floor
    r = ((hi - lo) >> 1) + 2
    return (max(c, 0), max(-c, 0), 0, 0, r)

def cb_to_mpc(a, P):
    import mpmath as mp
    if a is None: return mp.mpc(0), mp.mpf(0)
    s = mp.mpf(2) ** -P
    return mp.mpc((a[0] - a[1]) * s, (a[2] - a[3]) * s), a[4] * s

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

def lin_b(l, ds):
    s = 0
    for li, d in zip(l, ds): s += pt_mod(li) * d
    return s

def zip_long(f, fa, fb, xs, ys):
    out = []
    n = max(len(xs), len(ys))
    for i in range(n):
        if i < len(xs) and i < len(ys): out.append(f(xs[i], ys[i]))
        elif i < len(xs): out.append(fa(xs[i]))
        else: out.append(fb(ys[i]))
    return out

class T1Ops:
    def __init__(s, P, ds): s.P = P; s.ds = ds; s.sumds = sum(ds)
    def add(s, f, g):
        return (pt_add(f[0], g[0]), zip_long(pt_add, lambda a: a, lambda b: b, f[1], g[1]), f[2] + g[2])
    def neg(s, f): return (pt_neg(f[0]), [pt_neg(x) for x in f[1]], f[2])
    def sub(s, f, g): return s.add(f, s.neg(g))
    def cst(s, b, n):
        if n == 0: return (PT0, [], 0)
        v = n << s.P
        return ((0, v, 0, 0) if b else (v, 0, 0, 0), [], 0)
    def mul(s, f, g):
        P = s.P; cf, lf, ef = f; cg, lg, eg = g
        c = pt_mul(P, cf, cg)
        l = zip_long(lambda L, Mm: pt_add(pt_mul(P, cf, Mm), pt_mul(P, cg, L)), lambda L: pt_mul(P, cg, L), lambda Mm: pt_mul(P, cf, Mm), lf, lg)
        a = (lin_b(lf, s.ds) >> P) + 1; b = (lin_b(lg, s.ds) >> P) + 1
        F = pt_mod(cf) + a + ef; Gc = pt_mod(cg) + b
        e = ((a * b + F * eg + Gc * ef) >> P) + ((4 * s.sumds) >> P) + 4
        return (c, l, e)

def t1_cb(P, ds, f):
    """ball(c, lin + e) containing every value of f over the deviation box"""
    c, l, e = f
    return (c[0], c[1], c[2], c[3], (lin_b(l, ds) >> P) + 1 + e)

def t1_inv(P, ds, g):
    """residual inverse: candidate u = 1/cg - sum (M_i / cg^2) D_i, D = 1 - g u, |1/g - u| <= |u| d / (1 - d)."""
    o = T1Ops(P, ds)
    cg, lg, eg = g
    cu = pt_inv(P, cg); cu2 = pt_mul(P, cu, cu)
    lu = [pt_neg(pt_mul(P, Mm, cu2)) for Mm in lg]
    u = (cu, lu, 0)
    Dm = o.sub(o.cst(False, 1), o.mul(g, u))
    d = cb_up(t1_cb(P, ds, Dm))
    one = 1 << P
    if not (d < one): return None
    uu = cb_up(t1_cb(P, ds, u))
    return (cu, lu, ndiv(uu * d, one - d) + 1)

# moving-node Weierstrass check: nodes = list of (c, l) exact linear forms; vals = CB enclosures of p(node(D)) over the box
def w_inner_m(P, ds, ck, lk, nomk, nodes, oms, k):
    D = 1 << (P + P); sg = 0; sep = True; dis = True
    for idx, ((c, l), o) in enumerate(zip(nodes, oms)):
        if idx == k: continue
        dif = pt_add(ck, pt_neg(c))
        dl = zip_long(lambda a, b: pt_add(a, pt_neg(b)), lambda a: a, lambda b: pt_neg(b), lk, l)
        dr = (lin_b(dl, ds) >> P) + 1
        d2lo = cb_lo2((dif[0], dif[1], dif[2], dif[3], dr))
        di = nsub(distInf(ck, c), dr)
        D = (D * d2lo) >> (P + P)
        sg = sg + ndiv(o << P, nsub(di, nomk)) + 1
        sep = sep and (nomk < di); dis = dis and (0 < d2lo)
    return D, sg, sep, dis

def wcheck_m(P, ds, T, nodes, vals, oms, rads, verbose=False):
    Tlo2 = cb_lo2(T)
    if not (0 < Tlo2): return False
    n = len(nodes)
    if not (len(vals) == n and len(oms) == n and len(rads) == n): return False
    for k in range(n):
        ok = oms[k]; rk = rads[k]; nomk = n * ok
        D, sg, sep, dis = w_inner_m(P, ds, nodes[k][0], nodes[k][1], nomk, nodes, oms, k)
        vu = cb_up(vals[k]); one = 1 << P
        a = dis and ((vu * vu) << (4 * P)) <= ok * ok * Tlo2 * D
        b = (nomk <= rk) or (sep and sg < one and (ok << P) <= rk * nsub(one, sg))
        if not (a and b):
            if verbose: print('wcheck_m fail k', k, 'dis', dis, 'a', a, 'b', b, file=sys.stderr)
            return False
    return True

def w_claims_m(P, ds, T, nodes, vals):
    Tlo2 = cb_lo2(T); n = len(nodes); oms = []
    for k in range(n):
        D, _, _, _ = w_inner_m(P, ds, nodes[k][0], nodes[k][1], 0, nodes, [0] * n, k)
        vu = cb_up(vals[k])
        num = (vu * vu) << (4 * P); den = Tlo2 * D
        if den == 0: return None, None
        om = isqrt_ceil(-(-num // den)) if num > 0 else 0
        while om * om * den < num: om += 1
        oms.append(om)
    rads = []
    for k in range(n):
        nomk = n * oms[k]
        D, sg, sep, dis = w_inner_m(P, ds, nodes[k][0], nodes[k][1], nomk, nodes, oms, k)
        one = 1 << P
        if sep and sg < one:
            rk = min(-(-(oms[k] << P) // (one - sg)), nomk)
        else:
            rk = nomk
        rads.append(rk)
    return oms, rads

# ---------- second-order Taylor models in the box variables (T2) ----------
# T2 = (c, x, y, a, t, xx, xy, yy, e): value at deviations (X, Y, A, Tt) with |X| <= dx, |Y| <= dy, |A| <= da, |Tt| <= dt (2^-P units):
#   |v - (c + x X + y Y + a A + t Tt + xx X^2 + xy X Y + yy Y^2)| <= e      (all / 2^P)
# ds = (dx, dy, da, dt)
def t2_sups(P, ds, f):
    dx, dy, da, dt = ds
    s1xy = ((pt_mod(f[1]) * dx + pt_mod(f[2]) * dy) >> P) + 1
    s1e = ((pt_mod(f[3]) * da + pt_mod(f[4]) * dt) >> P) + 1
    s2 = ((((pt_mod(f[5]) * dx) >> P) * dx + ((pt_mod(f[6]) * dx) >> P) * dy + ((pt_mod(f[7]) * dy) >> P) * dy) >> P) + 4
    return s1xy, s1e, s2

class T2Ops:
    def __init__(s, P, ds):
        s.P = P; s.ds = ds
        dx, dy, da, dt = ds
        # rounding allowance (ulps): centre 2; linear 4 per coeff times delta; quadratic 6/8/6 times delta products
        s.rnd = 2 + ((4 * (dx + dy + da + dt)) >> P) + 1 + ((((6 * dx) >> P) * dx + ((8 * dx) >> P) * dy + ((6 * dy) >> P) * dy) >> P) + 4
    def add(s, f, g): return tuple(pt_add(f[i], g[i]) for i in range(8)) + (f[8] + g[8],)
    def neg(s, f): return tuple(pt_neg(f[i]) for i in range(8)) + (f[8],)
    def sub(s, f, g): return s.add(f, s.neg(g))
    def cst(s, b, n):
        v = n << s.P
        c = PT0 if n == 0 else ((0, v, 0, 0) if b else (v, 0, 0, 0))
        return (c,) + (PT0,) * 7 + (0,)
    def mul(s, f, g):
        P = s.P; m = lambda u, v: pt_mul(P, u, v); ad = pt_add
        cf, fx, fy, fa, ft, fxx, fxy, fyy, ef = f
        cg, gx, gy, ga, gt, gxx, gxy, gyy, eg = g
        c = m(cf, cg)
        x = ad(m(cf, gx), m(cg, fx)); y = ad(m(cf, gy), m(cg, fy))
        a = ad(m(cf, ga), m(cg, fa)); t = ad(m(cf, gt), m(cg, ft))
        xx = ad(ad(m(cf, gxx), m(cg, fxx)), m(fx, gx))
        xy = ad(ad(m(cf, gxy), m(cg, fxy)), ad(m(fx, gy), m(fy, gx)))
        yy = ad(ad(m(cf, gyy), m(cg, fyy)), m(fy, gy))
        f1xy, f1e, f2 = t2_sups(P, s.ds, f); g1xy, g1e, g2 = t2_sups(P, s.ds, g)
        D = f1e * (g1xy + g1e) + f1xy * g1e + (f1xy + f1e) * g2 + f2 * (g1xy + g1e) + f2 * g2
        supf = pt_mod(cf) + f1xy + f1e + f2; supg = pt_mod(cg) + g1xy + g1e + g2
        e = ((D + (supf + ef) * eg + supg * ef) >> P) + 1 + s.rnd
        return (c, x, y, a, t, xx, xy, yy, e)

def t2_cb(P, ds, f):
    s1xy, s1e, s2 = t2_sups(P, ds, f)
    c = f[0]
    return (c[0], c[1], c[2], c[3], s1xy + s1e + s2 + f[8])

def t2_inv(P, ds, g):
    o = T2Ops(P, ds)
    cg, gx, gy, ga, gt, gxx, gxy, gyy, eg = g
    m = lambda u, v: pt_mul(P, u, v)
    ic = pt_inv(P, cg); ic2 = m(ic, ic); ic3 = m(ic2, ic)
    ux = pt_neg(m(gx, ic2)); uy = pt_neg(m(gy, ic2)); ua = pt_neg(m(ga, ic2)); ut = pt_neg(m(gt, ic2))
    uxx = pt_add(m(m(gx, gx), ic3), pt_neg(m(gxx, ic2)))
    uxy = pt_add(m(m((gx[0] * 2, gx[1] * 2, gx[2] * 2, gx[3] * 2), gy), ic3), pt_neg(m(gxy, ic2)))
    uyy = pt_add(m(m(gy, gy), ic3), pt_neg(m(gyy, ic2)))
    u = (ic, ux, uy, ua, ut, uxx, uxy, uyy, 0)
    Dm = o.sub(o.cst(False, 1), o.mul(g, u))
    d = cb_up(t2_cb(P, ds, Dm))
    one = 1 << P
    if not (d < one): return None
    uu = cb_up(t2_cb(P, ds, u))
    return u[:8] + (ndiv(uu * d, one - d) + 1,)

def t2_of_node(c, j, hs):
    """quadratic moving node: c + jx X + jy Y + hxx X^2 + hxy XY + hyy Y^2 (exact, e = 0)"""
    return (c, j[0], j[1], PT0, PT0, hs[0], hs[1], hs[2], 0)

# moving-node Weierstrass check for T2 nodes (difference of nodes = T2 with e = 0 -> ball)
def w_inner_m2(P, ds, nk, nomk, nodes, oms, k):
    D = 1 << (P + P); sg = 0; sep = True; dis = True
    o = T2Ops(P, ds)
    for idx, (nd, om) in enumerate(zip(nodes, oms)):
        if idx == k: continue
        dif = o.sub(nk, nd)
        b = t2_cb(P, ds, dif)
        d2lo = cb_lo2(b)
        di = nsub(distInf(nk[0], nd[0]), b[4])
        D = (D * d2lo) >> (P + P)
        sg = sg + ndiv(om << P, nsub(di, nomk)) + 1
        sep = sep and (nomk < di); dis = dis and (0 < d2lo)
    return D, sg, sep, dis

def wcheck_m2(P, ds, T, nodes, vals, oms, rads, verbose=False):
    Tlo2 = cb_lo2(T)
    if not (0 < Tlo2): return False
    n = len(nodes)
    for k in range(n):
        ok = oms[k]; rk = rads[k]; nomk = n * ok
        D, sg, sep, dis = w_inner_m2(P, ds, nodes[k], nomk, nodes, oms, k)
        vu = cb_up(vals[k]); one = 1 << P
        a = dis and ((vu * vu) << (4 * P)) <= ok * ok * Tlo2 * D
        b = (nomk <= rk) or (sep and sg < one and (ok << P) <= rk * nsub(one, sg))
        if not (a and b):
            if verbose: print('wcheck_m2 fail k', k, 'dis', dis, 'a', a, 'b', b, file=sys.stderr)
            return False
    return True

def w_claims_m2(P, ds, T, nodes, vals):
    Tlo2 = cb_lo2(T); n = len(nodes); oms = []
    for k in range(n):
        D, _, _, _ = w_inner_m2(P, ds, nodes[k], 0, nodes, [0] * n, k)
        vu = cb_up(vals[k])
        num = (vu * vu) << (4 * P); den = Tlo2 * D
        if den == 0: return None, None
        om = isqrt_ceil(-(-num // den)) if num > 0 else 0
        while om * om * den < num: om += 1
        oms.append(om)
    rads = []
    for k in range(n):
        nomk = n * oms[k]
        D, sg, sep, dis = w_inner_m2(P, ds, nodes[k], nomk, nodes, oms, k)
        one = 1 << P
        rk = min(-(-(oms[k] << P) // (one - sg)), nomk) if (sep and sg < one) else nomk
        rads.append(rk)
    return oms, rads
