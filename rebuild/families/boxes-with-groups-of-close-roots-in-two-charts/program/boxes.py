# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""boxes.py: certificates for one box in two parameters, charts (x, y) and (x, t = 1 / y): the 120 roots over the centre of the box, for each a Taylor model
of order 6 with a remainder that covers the whole box, and the numbers that the Lean checks C41Case1Ops_v1 / C41Case1XTOps_v1 read."""
import argparse, concurrent.futures, fractions, json, math, os, sys, time
from collections import Counter
import mpmath as mp
from hypot_glibc import size


# three operations of plain Python give other last digits with other versions of Python and of the C library, so they are written out here
_abs, _sum = abs, sum


def root(z):
    """z ** 0.5 of an ordinary complex number"""
    n = size(z) ** 0.5; a = math.atan2(z.imag, z.real) * 0.5
    return complex(n * math.cos(a), n * math.sin(a))


def abs(z): return size(z) if type(z) is complex else _abs(z)


def sum(numbers):
    """ordinary complex numbers one after the other, everything else as in Python"""
    L = list(numbers)
    if not any(type(z) is complex for z in L): return _sum(L)
    s = 0
    for z in L: s = s + z
    return s


import boxes_base as G
import boxes_text as E
TK = G.TK

P = G.P
K = G.K
ONE = G.ONE
W1C = G.W1C
SQRT3_HALF = G.SQRT3_HALF

# ---------------------------------------------------------------------------
# 1. Exact Anisotropic `toCBXY` and `cbImNeg` Mirrors (`C41PfaffSmallTJ5Ops_v1` & `C41Case1Ops_v1`)
# ---------------------------------------------------------------------------
def _mul_pow_xy(P_, d, k, m):
    while k > 0:
        m = G.cdivP(P_, m * d)
        k -= 1
    return m

def _h_rad_xy(P_, dx, dy, d, A):
    if not A:
        return 0
    a = A[0]
    if d == 0:
        return G.cb_up((a[0], a[1], a[2], a[3], 0))
    return _mul_pow_xy(P_, dx, d, G.cb_up((a[0], a[1], a[2], a[3], 0))) + G.cdivP(P_, _h_rad_xy(P_, dx, dy, d - 1, A[1:]) * dy)

def cb_rad_xy(P_, Dc, f):
    co, ls, e = f
    if not ls:
        tail_co = co[1:] if co else []
        tot = 0
        for idx, A in enumerate(tail_co):
            tot += _h_rad_xy(P_, Dc[0], Dc[1], 1 + idx, A)
        return tot + e
    return TK.cbRad(P_, Dc, f)

def to_cb_xy(P_, Dc, f):
    c = TK.cen(f)
    return (c[0], c[1], c[2], c[3], cb_rad_xy(P_, Dc, f))

def cb_im_neg(b):
    _, _, ip, iq, r = b
    return (ip + r) < iq


# ---------------------------------------------------------------------------
# 2. Exact Case-1 Base Models & Evaluators (XY and XT)
# ---------------------------------------------------------------------------
def base_num_c1(chart, c1, c2):
    """Exact mpmath base invariants at (c1, c2) where c1 = x, c2 = y (XY) or t = 1/y (XT)."""
    x = mp.mpf(c1)
    if chart == "XY":
        y = mp.mpf(c2)
        t = mp.mpf(1) / y
        A2 = -x * x
        A3 = -y * y
        den = y**3 - x**3
        mu2 = -x * (1 + y**3) / den
        mu3 = y * (1 + x**3) / den
        mu3h = mu3 / (t * t)
        S = 1 + mu2 + mu3
        w1, w2, w3 = 1 / S, mu2 / S, mu3 / S
        w3h = mu3h / S
    else:
        t = mp.mpf(c2)
        y = (mp.mpf(1) / t) if t != 0 else mp.inf
        A2 = -x * x
        A3 = (-1 / (t * t)) if t != 0 else -mp.inf
        den = 1 - (x**3) * (t**3)
        mu2 = -x * (1 + t**3) / den
        mu3h = (1 + x**3) / den
        mu3 = (t * t) * mu3h
        S = 1 + mu2 + mu3
        w1, w2, w3h = 1 / S, mu2 / S, mu3h / S
        w3 = (t * t) * w3h
    return dict(chart=chart, sg3=True, x=x, y=y, t=t, a2=mp.mpc(x), a3=mp.mpc(y) if y != mp.inf else None,
                A2=mp.mpc(A2), A3=mp.mpc(A3) if A3 != -mp.inf else None,
                mu2=mp.mpc(mu2), mu3=mp.mpc(mu3), mu3h=mp.mpc(mu3h),
                w1=mp.mpc(w1), w2=mp.mpc(w2), w3=mp.mpc(w3), w3h=mp.mpc(w3h))

def eval_base_c1xy(Kv, Dc, x0_pt, y0_pt, bn):
    one = TK.tk_cst(P, False, 1)
    x = TK.tk_add(TK.tk_ofPt(x0_pt), G.tk_varX())
    y = TK.tk_add(TK.tk_ofPt(y0_pt), G.tk_varY())
    x2 = G.tk_sq(Kv, Dc, x); y2 = G.tk_sq(Kv, Dc, y)
    x3 = G.tk_cube(Kv, Dc, x); y3 = G.tk_cube(Kv, Dc, y)
    A2 = TK.tk_neg(x2); A3 = TK.tk_neg(y2)
    den = TK.tk_sub(y3, x3)
    invDen = G.make_inv_cand(Kv, Dc, den)
    invX = G.make_inv_cand(Kv, Dc, x)
    iDen = G.cert_inv(Kv, Dc, den, invDen)
    iX = G.cert_inv(Kv, Dc, x, invX)
    if iDen is None or iX is None:
        return None, None
    mu2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_neg(x), TK.tk_add(one, y3)), iDen)
    mu3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, y, TK.tk_add(one, x3)), iDen)
    S = TK.tk_add(TK.tk_add(one, mu2), mu3)
    invS = G.make_inv_cand(Kv, Dc, S)
    iS = G.cert_inv(Kv, Dc, S, invS)
    if iS is None:
        return None, None
    w1 = iS
    w2 = TK.tk_mul(P, Kv, Dc, mu2, iS)
    w3 = TK.tk_mul(P, Kv, Dc, mu3, iS)
    a3a2 = TK.tk_mul(P, Kv, Dc, y, iX)
    checks = [x, y, A2, A3, TK.tk_sub(one, A2), TK.tk_sub(one, A3), TK.tk_sub(A2, A3),
              mu2, mu3, TK.tk_sub(G.tk_pow4(Kv, Dc, A3), G.tk_sq(Kv, Dc, mu3))]
    for item in checks:
        if not G.cb_nz(to_cb_xy(P, Dc, item)):
            return None, None
    bm = dict(sg3=True, a2=x, a3=y, A2=A2, A3=A3, w1=w1, w2=w2, w3=w3, mu2=mu2, mu3=mu3, a3a2=a3a2)
    bc = dict(invDen=invDen, invS=invS, invX=invX)
    return bm, bc

def eval_base_c1xt(Kv, Dc, x0_pt, t0_pt, bn):
    one = TK.tk_cst(P, False, 1)
    x = TK.tk_add(TK.tk_ofPt(x0_pt), G.tk_varX())
    t = TK.tk_add(TK.tk_ofPt(t0_pt), G.tk_varY())
    x2 = G.tk_sq(Kv, Dc, x); x3 = G.tk_cube(Kv, Dc, x)
    t2 = G.tk_sq(Kv, Dc, t); t3 = G.tk_cube(Kv, Dc, t); t4 = G.tk_sq(Kv, Dc, t2)
    A2 = TK.tk_neg(x2)
    den = TK.tk_sub(one, TK.tk_mul(P, Kv, Dc, x3, t3))
    invDen = G.make_inv_cand(Kv, Dc, den)
    iDen = G.cert_inv(Kv, Dc, den, invDen)
    if iDen is None:
        return None, None
    mu2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_neg(x), TK.tk_add(one, t3)), iDen)
    mu3h = TK.tk_mul(P, Kv, Dc, TK.tk_add(one, x3), iDen)
    S = TK.tk_add(TK.tk_add(one, mu2), TK.tk_mul(P, Kv, Dc, t2, mu3h))
    invS = G.make_inv_cand(Kv, Dc, S)
    iS = G.cert_inv(Kv, Dc, S, invS)
    if iS is None:
        return None, None
    w1 = iS; w2 = TK.tk_mul(P, Kv, Dc, mu2, iS); w3h = TK.tk_mul(P, Kv, Dc, mu3h, iS)
    t6 = G.tk_sq(Kv, Dc, t3); t12 = G.tk_sq(Kv, Dc, t6)
    checks = [x, A2, TK.tk_sub(one, A2), TK.tk_add(one, t2),
              TK.tk_add(one, TK.tk_mul(P, Kv, Dc, A2, t2)), mu2, mu3h,
              TK.tk_sub(one, TK.tk_mul(P, Kv, Dc, t12, G.tk_sq(Kv, Dc, mu3h)))]
    for item in checks:
        if not G.cb_nz(to_cb_xy(P, Dc, item)):
            return None, None
    bm = dict(x=x, t=t, t2=t2, t3=t3, t4=t4, A2=A2, mu2=mu2, mu3h=mu3h, w1=w1, w2=w2, w3h=w3h)
    bc = dict(invDen=invDen, invS=invS)
    return bm, bc

def drop_base_c1xy(Kd, Dc, bm):
    return {k: (v if k == "sg3" else G.drop_order(Kd, Dc, v)) for k, v in bm.items()}

def drop_base_c1xt(Kd, Dc, bm):
    return {k: G.drop_order(Kd, Dc, v) for k, v in bm.items()}

# --- XY chart Case-1 evaluators (`sg2 = -1, sg3 = -1`) ---
def eval_T12_c1xy(Kv, Dc, bm, s, v):
    return TK.tk_neg(G.eval_T12(Kv, Dc, bm, s, v))

def eval_T13_c1xy(Kv, Dc, bm, v):
    one = TK.tk_cst(P, False, 1)
    return TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_sub(one, bm["A3"]), TK.tk_sub(bm["A3"], G.tk_sq(Kv, Dc, v))))

def eval_T23_c1xy(Kv, Dc, bm, s):
    return TK.tk_mul(P, Kv, Dc, TK.tk_sub(bm["A2"], bm["A3"]),
                     TK.tk_sub(bm["A3"], TK.tk_mul(P, Kv, Dc, bm["A2"], G.tk_sq(Kv, Dc, s))))

def eval_EwSlope_c1xy(Kv, Dc, bm, s, v, u12, u13, u23):
    c1 = TK.tk_cst(P, False, 1); c2 = TK.tk_cst(P, False, 2); c3 = TK.tk_cst(P, False, 3)
    s2 = G.tk_sq(Kv, Dc, s); s3 = TK.tk_mul(P, Kv, Dc, s, s2)
    v2 = G.tk_sq(Kv, Dc, v); v3 = TK.tk_mul(P, Kv, Dc, v, v2)
    a2_3 = G.tk_cube(Kv, Dc, bm["a2"]); a2_4 = TK.tk_mul(P, Kv, Dc, bm["a2"], a2_3)
    a3_3 = G.tk_cube(Kv, Dc, bm["a3"]); a3_4 = TK.tk_mul(P, Kv, Dc, bm["a3"], a3_3)
    u12_2 = G.tk_sq(Kv, Dc, u12); u13_2 = G.tk_sq(Kv, Dc, u13); u23_2 = G.tk_sq(Kv, Dc, u23)
    u12_3 = TK.tk_mul(P, Kv, Dc, u12, u12_2); u13_3 = TK.tk_mul(P, Kv, Dc, u13, u13_2); u23_3 = TK.tk_mul(P, Kv, Dc, u23, u23_2)
    inv3v2 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, v2))
    if inv3v2 is None: return None
    qv3 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, TK.tk_mul(P, Kv, Dc, bm["mu2"], bm["A2"])), s2))
    qv = TK.tk_mul(P, Kv, Dc, qv3, inv3v2)
    qT12 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_sub(c1, bm["A2"]),
                               TK.tk_sub(TK.tk_mul(P, Kv, Dc, bm["A2"], TK.tk_mul(P, Kv, Dc, c2, s)),
                                         TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv))))
    qT13 = TK.tk_mul(P, Kv, Dc, TK.tk_sub(c1, bm["A3"]), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv))
    qT23 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_sub(bm["A2"], bm["A3"]), bm["A2"]), TK.tk_mul(P, Kv, Dc, c2, s)))
    inv2u12 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u12))
    inv2u13 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u13))
    inv2u23 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u23))
    if None in (inv2u12, inv2u13, inv2u23): return None
    qu12 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u12_2), inv2u12), qT12))
    qu13 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u13_2), inv2u13), qT13))
    qu23 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u23_2), inv2u23), qT23))
    qs2 = TK.tk_mul(P, Kv, Dc, c2, s); qs3 = TK.tk_mul(P, Kv, Dc, c3, s2)
    qv2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv)
    qu12_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u12_2), qu12)
    qu13_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u13_2), qu13)
    qu23_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u23_2), qu23)
    P1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u12_3), TK.tk_mul(P, Kv, Dc, a3_3, u23_3))
    qP1 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, Dc, qv3, u12_3), TK.tk_mul(P, Kv, Dc, v3, qu12_3)),
                    TK.tk_mul(P, Kv, Dc, a3_3, qu23_3))
    Q1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, a2_4, s2), v2)
    qQ1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, a2_4, qs2), qv2)
    P1Q1 = TK.tk_mul(P, Kv, Dc, P1, Q1)
    qP1Q1 = TK.tk_add(TK.tk_mul(P, Kv, Dc, qP1, Q1), TK.tk_mul(P, Kv, Dc, P1, qQ1))
    qT1 = TK.tk_mul(P, Kv, Dc, bm["a3"], TK.tk_add(P1Q1, TK.tk_mul(P, Kv, Dc, s, qP1Q1)))
    P2 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u13_3), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, s3, a2_3), u23_3))
    qP2 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, Dc, qv3, u13_3), TK.tk_mul(P, Kv, Dc, v3, qu13_3)),
                    TK.tk_mul(P, Kv, Dc, a2_3, TK.tk_add(TK.tk_mul(P, Kv, Dc, qs3, u23_3), TK.tk_mul(P, Kv, Dc, s3, qu23_3))))
    Q2 = TK.tk_sub(a3_4, v2); qQ2 = TK.tk_neg(qv2)
    qT2 = TK.tk_mul(P, Kv, Dc, bm["a2"], TK.tk_add(TK.tk_mul(P, Kv, Dc, qP2, Q2), TK.tk_mul(P, Kv, Dc, P2, qQ2)))
    return TK.tk_sub(qT1, qT2)

# --- XT chart Case-1 evaluators (exact mirror of `C41Case1XTOps_v1.lean`) ---
def eval_rho_xt(Kv, Dc, bm, s):
    return TK.tk_sub(bm["mu3h"], TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu2"], bm["A2"]), G.tk_cube(Kv, Dc, s)))

def eval_T12_xt(Kv, Dc, bm, s, v):
    one = TK.tk_cst(P, False, 1)
    return TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_sub(one, bm["A2"]),
                               TK.tk_sub(TK.tk_mul(P, Kv, Dc, bm["A2"], G.tk_sq(Kv, Dc, s)), G.tk_sq(Kv, Dc, v))))

def eval_T13_xt(Kv, Dc, bm, v):
    one = TK.tk_cst(P, False, 1)
    return TK.tk_mul(P, Kv, Dc, TK.tk_add(one, bm["t2"]), TK.tk_add(one, TK.tk_mul(P, Kv, Dc, bm["t2"], G.tk_sq(Kv, Dc, v))))

def eval_T23_xt(Kv, Dc, bm, s):
    one = TK.tk_cst(P, False, 1)
    a2t2 = TK.tk_mul(P, Kv, Dc, bm["A2"], bm["t2"])
    return TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_add(one, a2t2), TK.tk_add(one, TK.tk_mul(P, Kv, Dc, a2t2, G.tk_sq(Kv, Dc, s)))))

def eval_Ew_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    one = TK.tk_cst(P, False, 1)
    s2 = G.tk_sq(Kv, Dc, s); s3 = G.tk_cube(Kv, Dc, s)
    v2 = G.tk_sq(Kv, Dc, v); v3 = G.tk_cube(Kv, Dc, v)
    x3 = G.tk_cube(Kv, Dc, bm["x"]); x4 = G.tk_pow4(Kv, Dc, bm["x"])
    u12_3 = G.tk_cube(Kv, Dc, u12); u13_3 = G.tk_cube(Kv, Dc, u13h); u23_3 = G.tk_cube(Kv, Dc, u23h)
    p1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u12_3), TK.tk_mul(P, Kv, Dc, bm["t3"], u23_3))
    q1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, x4, s2), v2)
    t1 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, s, p1), q1)
    p2 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u13_3), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, s3, x3), u23_3))
    q2 = TK.tk_sub(one, TK.tk_mul(P, Kv, Dc, bm["t4"], v2))
    t2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], bm["t3"]), p2), q2)
    return TK.tk_sub(t1, t2)

def eval_N3_xt(Kv, Dc, bm, s, v):
    return TK.tk_mul(P, Kv, Dc, TK.tk_neg(bm["A2"]), TK.tk_sub(G.tk_cube(Kv, Dc, v), G.tk_cube(Kv, Dc, s)))

def eval_N5_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    one = TK.tk_cst(P, False, 1)
    s3 = G.tk_cube(Kv, Dc, s); v3 = G.tk_cube(Kv, Dc, v); x3 = G.tk_cube(Kv, Dc, bm["x"])
    x3s3 = TK.tk_mul(P, Kv, Dc, x3, s3)
    W12 = TK.tk_mul(P, Kv, Dc, x3s3, G.tk_cube(Kv, Dc, u12))
    term0 = TK.tk_mul(P, Kv, Dc, TK.tk_sub(one, bm["A2"]), TK.tk_mul(P, Kv, Dc, v3, W12))
    termA = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["A2"], TK.tk_add(one, bm["t2"])),
                      TK.tk_mul(P, Kv, Dc, v3, G.tk_cube(Kv, Dc, u13h)))
    termB = TK.tk_mul(P, Kv, Dc, TK.tk_add(one, TK.tk_mul(P, Kv, Dc, bm["A2"], bm["t2"])),
                      TK.tk_mul(P, Kv, Dc, x3s3, G.tk_cube(Kv, Dc, u23h)))
    return TK.tk_add(term0, TK.tk_mul(P, Kv, Dc, bm["t3"], TK.tk_sub(termA, termB)))

def eval_DeltaN_xt(Kv, Dc, bm, s, v):
    one = TK.tk_cst(P, False, 1)
    s2 = G.tk_sq(Kv, Dc, s); v2 = G.tk_sq(Kv, Dc, v)
    t1 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["A2"], TK.tk_add(one, TK.tk_mul(P, Kv, Dc, bm["A2"], bm["t2"]))), s2))
    t2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["t4"], TK.tk_mul(P, Kv, Dc, bm["A2"], TK.tk_sub(one, bm["A2"]))),
                   TK.tk_mul(P, Kv, Dc, s2, v2))
    t3 = TK.tk_mul(P, Kv, Dc, TK.tk_add(one, bm["t2"]), v2)
    return TK.tk_add(TK.tk_add(t1, t2), t3)

def eval_Z1_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    one = TK.tk_cst(P, False, 1)
    n3 = eval_N3_xt(Kv, Dc, bm, s, v)
    n5 = eval_N5_xt(Kv, Dc, bm, s, v, u12, u13h, u23h)
    W12 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_cube(Kv, Dc, bm["x"]), G.tk_cube(Kv, Dc, s)), G.tk_cube(Kv, Dc, u12))
    z12 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["w2"], TK.tk_sub(one, bm["A2"])), W12)
    z13 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["w3h"], TK.tk_mul(P, Kv, Dc, bm["t3"], TK.tk_add(one, bm["t2"]))),
                    G.tk_cube(Kv, Dc, u13h))
    return TK.tk_add(TK.tk_mul(P, Kv, Dc, n3, TK.tk_add(z12, z13)), TK.tk_mul(P, Kv, Dc, bm["w3h"], n5))

def eval_EwSlope_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    c1 = TK.tk_cst(P, False, 1); c2 = TK.tk_cst(P, False, 2); c3 = TK.tk_cst(P, False, 3)
    s2 = G.tk_sq(Kv, Dc, s); s3 = TK.tk_mul(P, Kv, Dc, s, s2)
    v2 = G.tk_sq(Kv, Dc, v); v3 = TK.tk_mul(P, Kv, Dc, v, v2)
    x3 = G.tk_cube(Kv, Dc, bm["x"]); x4 = TK.tk_mul(P, Kv, Dc, bm["x"], x3)
    u12_2 = G.tk_sq(Kv, Dc, u12); u13_2 = G.tk_sq(Kv, Dc, u13h); u23_2 = G.tk_sq(Kv, Dc, u23h)
    u12_3 = TK.tk_mul(P, Kv, Dc, u12, u12_2); u13_3 = TK.tk_mul(P, Kv, Dc, u13h, u13_2); u23_3 = TK.tk_mul(P, Kv, Dc, u23h, u23_2)
    inv3v2 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, v2))
    if inv3v2 is None: return None
    qv3 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, TK.tk_mul(P, Kv, Dc, bm["mu2"], bm["A2"])), s2))
    qv = TK.tk_mul(P, Kv, Dc, qv3, inv3v2)
    qT12 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_sub(c1, bm["A2"]),
                               TK.tk_sub(TK.tk_mul(P, Kv, Dc, bm["A2"], TK.tk_mul(P, Kv, Dc, c2, s)),
                                         TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv))))
    qT13 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_add(c1, bm["t2"]), bm["t2"]),
                     TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv))
    A2t2 = TK.tk_mul(P, Kv, Dc, bm["A2"], bm["t2"])
    qT23 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_add(c1, A2t2), A2t2), TK.tk_mul(P, Kv, Dc, c2, s)))
    inv2u12 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u12))
    inv2u13 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u13h))
    inv2u23 = TK.tk_inv(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, u23h))
    if None in (inv2u12, inv2u13, inv2u23): return None
    qu12 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u12_2), inv2u12), qT12))
    qu13 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u13_2), inv2u13), qT13))
    qu23 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, u23_2), inv2u23), qT23))
    qs2 = TK.tk_mul(P, Kv, Dc, c2, s); qs3 = TK.tk_mul(P, Kv, Dc, c3, s2)
    qv2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c2, v), qv)
    qu12_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u12_2), qu12)
    qu13_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u13_2), qu13)
    qu23_3 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, c3, u23_2), qu23)
    P1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u12_3), TK.tk_mul(P, Kv, Dc, bm["t3"], u23_3))
    qP1 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, Dc, qv3, u12_3), TK.tk_mul(P, Kv, Dc, v3, qu12_3)),
                    TK.tk_mul(P, Kv, Dc, bm["t3"], qu23_3))
    Q1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, x4, s2), v2)
    qQ1 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, x4, qs2), qv2)
    P1Q1 = TK.tk_mul(P, Kv, Dc, P1, Q1)
    qP1Q1 = TK.tk_add(TK.tk_mul(P, Kv, Dc, qP1, Q1), TK.tk_mul(P, Kv, Dc, P1, qQ1))
    qT1 = TK.tk_add(P1Q1, TK.tk_mul(P, Kv, Dc, s, qP1Q1))
    P2 = TK.tk_sub(TK.tk_mul(P, Kv, Dc, v3, u13_3), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, s3, x3), u23_3))
    qP2 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, Dc, qv3, u13_3), TK.tk_mul(P, Kv, Dc, v3, qu13_3)),
                    TK.tk_mul(P, Kv, Dc, x3, TK.tk_add(TK.tk_mul(P, Kv, Dc, qs3, u23_3), TK.tk_mul(P, Kv, Dc, s3, qu23_3))))
    Q2 = TK.tk_sub(c1, TK.tk_mul(P, Kv, Dc, bm["t4"], v2))
    qQ2 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, bm["t4"], qv2))
    qT2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], bm["t3"]),
                    TK.tk_add(TK.tk_mul(P, Kv, Dc, qP2, Q2), TK.tk_mul(P, Kv, Dc, P2, qQ2)))
    return TK.tk_sub(qT1, qT2)

def eval_PolyHolder_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    c9 = TK.tk_cst(P, False, 9); c24 = TK.tk_cst(P, False, 24)
    n3 = eval_N3_xt(Kv, Dc, bm, s, v)
    n5 = eval_N5_xt(Kv, Dc, bm, s, v, u12, u13h, u23h)
    n3c = G.tk_conj(n3)
    Rh = G.tk_normSq(Kv, Dc, n3)
    Qh = G.tk_re(TK.tk_mul(P, Kv, Dc, n5, n3c))
    Sh = G.tk_normSq(Kv, Dc, n5)
    s2 = G.tk_sq(Kv, Dc, s); v2 = G.tk_sq(Kv, Dc, v)
    w3 = TK.tk_mul(P, Kv, Dc, bm["t2"], bm["w3h"])
    C1h = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, bm["w1"], s2), TK.tk_mul(P, Kv, Dc, bm["w2"], v2)),
                    TK.tk_mul(P, Kv, Dc, w3, TK.tk_mul(P, Kv, Dc, s2, v2)))
    z1 = eval_Z1_xt(Kv, Dc, bm, s, v, u12, u13h, u23h)
    sN2 = G.tk_normSq(Kv, Dc, s); sN6 = G.tk_cube(Kv, Dc, sN2)
    E3df = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, G.tk_cube(Kv, Dc, C1h), G.tk_sq(Kv, Dc, z1)),
                     TK.tk_mul(P, Kv, Dc, G.tk_cube(Kv, Dc, G.tk_conj(s2)), G.tk_sq(Kv, Dc, n3c)))
    uM = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, bm["w1"], bm["w2"]), TK.tk_mul(P, Kv, Dc, bm["w1"], w3)),
                   TK.tk_mul(P, Kv, Dc, bm["w2"], w3))
    lhs = TK.tk_mul(P, Kv, Dc, G.tk_re(E3df), TK.tk_add(Rh, TK.tk_mul(P, Kv, Dc, c9, TK.tk_mul(P, Kv, Dc, bm["w3h"], Qh))))
    rhs = TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, sN6),
                    G.tk_cube(Kv, Dc, TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, uM, Rh),
                                                          TK.tk_mul(P, Kv, Dc, c9, TK.tk_mul(P, Kv, Dc, bm["w3h"], Qh))),
                                                TK.tk_mul(P, Kv, Dc, c24, TK.tk_mul(P, Kv, Dc, G.tk_sq(Kv, Dc, bm["w3h"]), Sh)))))
    return TK.tk_sub(lhs, rhs)

def eval_J5Mat_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    one = TK.tk_cst(P, False, 1)
    half = G.tk_half()
    h3 = G.tk_three_half()
    n3 = eval_N3_xt(Kv, Dc, bm, s, v)
    n5 = eval_N5_xt(Kv, Dc, bm, s, v, u12, u13h, u23h)
    iv = TK.tk_inv(P, Kv, Dc, v); in3 = TK.tk_inv(P, Kv, Dc, n3)
    iA2 = TK.tk_inv(P, Kv, Dc, bm["A2"]); iS = TK.tk_inv(P, Kv, Dc, s)
    if None in (iv, in3, iA2, iS): return None
    lam = TK.tk_mul(P, Kv, Dc, bm["w3h"], TK.tk_mul(P, Kv, Dc, n5, in3))
    p12 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], s), u12)
    p13 = TK.tk_mul(P, Kv, Dc, bm["t"], u13h)
    p23h = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], s), u23h), iv)
    p23 = TK.tk_mul(P, Kv, Dc, bm["t"], p23h)
    p25 = TK.tk_mul(P, Kv, Dc, s, iv); p35 = iv
    q12 = G.tk_cube(Kv, Dc, p12); q13 = G.tk_cube(Kv, Dc, p13)
    q23 = G.tk_cube(Kv, Dc, p23); q25 = G.tk_cube(Kv, Dc, p25); q35 = G.tk_cube(Kv, Dc, p35)
    v2 = G.tk_sq(Kv, Dc, v); is2 = G.tk_sq(Kv, Dc, iS)
    b2 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, iA2, is2), v2)
    b3 = TK.tk_neg(TK.tk_mul(P, Kv, Dc, bm["t2"], v2))
    w3 = TK.tk_mul(P, Kv, Dc, bm["t2"], bm["w3h"])
    w23 = TK.tk_add(bm["w2"], w3)
    Z1 = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["w2"], TK.tk_sub(one, bm["A2"])), q12),
                             TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["w3h"], TK.tk_mul(P, Kv, Dc, bm["t3"], TK.tk_add(one, bm["t2"]))), G.tk_cube(Kv, Dc, u13h))), lam)
    c12 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p12), G.tk_sq(Kv, Dc, TK.tk_sub(one, bm["A2"]))))
    c13 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["t"], G.tk_pow5(Kv, Dc, u13h)), G.tk_sq(Kv, Dc, TK.tk_add(one, bm["t2"]))))
    c15 = h3
    c23 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["t"], G.tk_pow5(Kv, Dc, p23h)), G.tk_sq(Kv, Dc, TK.tk_add(one, TK.tk_mul(P, Kv, Dc, bm["A2"], bm["t2"])))))
    c25 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p25), G.tk_sq(Kv, Dc, bm["A2"])))
    c35_t4 = TK.tk_mul(P, Kv, Dc, h3, G.tk_pow5(Kv, Dc, p35))
    d12 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p12), G.tk_sq(Kv, Dc, TK.tk_sub(b2, one))))
    d13 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p13), G.tk_sq(Kv, Dc, TK.tk_sub(b3, one))))
    d23 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p23), G.tk_sq(Kv, Dc, TK.tk_sub(b3, b2))))
    d25 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p25), G.tk_sq(Kv, Dc, b2)))
    d35 = TK.tk_mul(P, Kv, Dc, h3, TK.tk_mul(P, Kv, Dc, G.tk_pow5(Kv, Dc, p35), G.tk_sq(Kv, Dc, b3)))
    mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
    r0 = [TK.tk_neg(mul(half, mul(bm["w2"], q12))), TK.tk_neg(mul(half, mul(w3, q13))),
          TK.tk_add(TK.tk_add(mul(bm["w2"], c12), mul(w3, c13)), mul(lam, c15)),
          TK.tk_neg(mul(bm["w2"], c12)), TK.tk_neg(mul(bm["t4"], mul(lam, c15)))]
    r1 = [TK.tk_add(Z1, mul(half, TK.tk_add(TK.tk_add(mul(bm["w1"], q12), mul(w3, q23)), mul(lam, q25)))),
          TK.tk_neg(mul(half, mul(w3, q23))), TK.tk_neg(mul(bm["w1"], c12)),
          TK.tk_add(TK.tk_add(mul(bm["w1"], c12), mul(w3, c23)), mul(lam, c25)),
          TK.tk_neg(mul(bm["t4"], mul(lam, c25)))]
    r2 = [TK.tk_neg(mul(half, mul(bm["w2"], q23))),
          TK.tk_add(Z1, mul(half, TK.tk_add(TK.tk_add(mul(bm["w1"], q13), mul(bm["w2"], q23)), mul(lam, q35)))),
          TK.tk_neg(mul(bm["w1"], c13)), TK.tk_neg(mul(bm["w2"], c23)), TK.tk_neg(mul(lam, c35_t4))]
    r3 = [TK.tk_neg(mul(half, mul(bm["w2"], q25))), TK.tk_neg(mul(half, mul(w3, q35))),
          TK.tk_neg(mul(bm["w1"], c15)), TK.tk_neg(mul(bm["w2"], c25)),
          TK.tk_add(mul(bm["t4"], TK.tk_add(mul(bm["w1"], c15), mul(bm["w2"], c25))), mul(w3, c35_t4))]
    r4 = [TK.tk_neg(TK.tk_add(TK.tk_add(mul(bm["w1"], d12), mul(w23, d23)), mul(lam, d25))),
          TK.tk_add(TK.tk_add(mul(bm["w1"], d13), mul(w23, d23)), mul(lam, d35)),
          mul(half, mul(bm["w1"], TK.tk_sub(q12, q13))),
          TK.tk_neg(TK.tk_add(Z1, mul(half, TK.tk_add(TK.tk_add(mul(bm["w1"], q12), mul(w23, q23)), mul(lam, q25))))),
          mul(bm["t4"], mul(half, mul(lam, TK.tk_sub(q25, q35))))]
    return [r0, r1, r2, r3, r4]

def make_poly_Q_from_M(Kv, Dc, M_tm):
    """Given 5x5 TK matrix `M_tm` (order Kv), compute compact polynomial inverse `Q_tk` checking Neumann < 1."""
    if M_tm is None: return None
    # Constant matrix M0 -> invert in mpmath, then refine polynomial Q up to degree Kv (or 1)!
    M0 = mp.matrix([[E.pt_to_mpc(M_tm[i][j][0][0][0]) for j in range(5)] for i in range(5)])
    try:
        Q0 = M0 ** (-1)
    except Exception:
        return None
    # First try constant Q (degree 0), then degree 1 if needed!
    Q_cst = [[([[E.pt_of_mpc(Q0[i, j])]], [], 0) for j in range(5)] for i in range(5)]
    def check_neumann(Q_tk):
        one = TK.tk_cst(P, False, 1)
        for i in range(5):
            rs = 0
            for j in range(5):
                acc = TK.tk_cst(P, False, 0)
                for k in range(5):
                    acc = TK.tk_add(acc, TK.tk_mul(P, Kv, Dc, Q_tk[i][k], M_tm[k][j]))
                entry = TK.tk_sub(one, acc) if i == j else acc
                rs += G.cb_up(TK.tk_toCB(P, Dc, entry))
            if rs >= ONE:
                return False
        return True
    if check_neumann(Q_cst):
        return Q_cst
    # Degree-1 linear Taylor inverse Q = Q0 - Q0 * dM * Q0
    if Kv >= 1:
        def get_c1(f):
            c10 = E.pt_to_mpc(f[0][1][0]) if len(f[0]) > 1 and len(f[0][1]) > 0 else mp.mpc(0)
            c01 = E.pt_to_mpc(f[0][1][1]) if len(f[0]) > 1 and len(f[0][1]) > 1 else mp.mpc(0)
            return c10, c01
        Mx = mp.matrix([[get_c1(M_tm[i][j])[0] for j in range(5)] for i in range(5)])
        My = mp.matrix([[get_c1(M_tm[i][j])[1] for j in range(5)] for i in range(5)])
        Qx = -(Q0 * Mx * Q0)
        Qy = -(Q0 * My * Q0)
        Q_lin = [[([[E.pt_of_mpc(Q0[i, j])], [E.pt_of_mpc(Qx[i, j]), E.pt_of_mpc(Qy[i, j])]], [], 0)
                  for j in range(5)] for i in range(5)]
        if check_neumann(Q_lin):
            return Q_lin
    return None

# ---------------------------------------------------------------------------
# 3. Exact Degenerate Checks (`degen4` and `degen9`) for XY and XT
# ---------------------------------------------------------------------------
def check_degen4_xt(Kd, Dc, bmD):
    A2_2 = G.tk_sq(Kd, Dc, bmD["A2"])
    t6 = G.tk_sq(Kd, Dc, bmD["t3"])
    t3 = TK.tk_mul(P, Kd, Dc, TK.tk_mul(P, Kd, Dc, t6, bmD["mu3h"]), A2_2)
    for expr in (TK.tk_add(TK.tk_add(A2_2, bmD["mu2"]), t3),
                 TK.tk_sub(TK.tk_add(A2_2, bmD["mu2"]), t3),
                 TK.tk_add(TK.tk_sub(A2_2, bmD["mu2"]), t3),
                 TK.tk_sub(TK.tk_sub(A2_2, bmD["mu2"]), t3)):
        if not G.cb_nz(to_cb_xy(P, Dc, expr)):
            return False
    return True

def build_degen9_xt(Kd, Dc, bmD, bn):
    one = TK.tk_cst(P, False, 1)
    invA2 = TK.tk_inv(P, Kd, Dc, bmD["A2"])
    if invA2 is None: return None
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    oms = [one, omgT, omg2T]
    b2s = [TK.tk_mul(P, Kd, Dc, o, invA2) for o in oms]
    A2n, tn = bn["A2"], bn["t"]
    p12_cands, p13_cands, p23_cands = [], [], []
    p12_ok, p13_ok = [], []
    for ix in range(3):
        b2n = (W1C ** ix) / A2n
        g12 = TK.tk_mul(P, Kd, Dc, TK.tk_sub(one, bmD["A2"]), TK.tk_sub(one, b2s[ix]))
        c12 = G.make_rsqrt_cand(Kd, g12, 1 / mp.sqrt((1 - A2n) * (1 - b2n)))
        r12 = G.cert_rsqrt(Kd, Dc, g12, c12)
        if r12 is None: return None
        p12_cands.append(c12); p12_ok.append(r12)
    for iy in range(3):
        om3n = W1C ** iy
        g13 = TK.tk_mul(P, Kd, Dc, TK.tk_add(one, bmD["t2"]), TK.tk_add(one, TK.tk_mul(P, Kd, Dc, oms[iy], bmD["t2"])))
        c13 = G.make_rsqrt_cand(Kd, g13, 1 / mp.sqrt((1 + tn**2) * (1 + om3n * tn**2)))
        r13 = G.cert_rsqrt(Kd, Dc, g13, c13)
        if r13 is None: return None
        p13_cands.append(c13); p13_ok.append(r13)
    for ix in range(3):
        for iy in range(3):
            b2n = (W1C ** ix) / A2n; om3n = W1C ** iy
            g23 = TK.tk_mul(P, Kd, Dc, TK.tk_add(one, TK.tk_mul(P, Kd, Dc, bmD["A2"], bmD["t2"])),
                            TK.tk_add(b2s[ix], TK.tk_mul(P, Kd, Dc, oms[iy], bmD["t2"])))
            c23 = G.make_rsqrt_cand(Kd, g23, 1 / mp.sqrt((1 + A2n * tn**2) * (b2n + om3n * tn**2)))
            r23 = G.cert_rsqrt(Kd, Dc, g23, c23)
            if r23 is None: return None
            p23_cands.append(c23)
            q12 = G.tk_cube(Kd, Dc, p12_ok[ix]); q13h = G.tk_cube(Kd, Dc, p13_ok[iy]); q23h = G.tk_cube(Kd, Dc, r23)
            t3q23 = TK.tk_mul(P, Kd, Dc, bmD["t3"], q23h)
            for s12 in (q12, TK.tk_neg(q12)):
                for s13h in (q13h, TK.tk_neg(q13h)):
                    ew = TK.tk_add(TK.tk_neg(TK.tk_mul(P, Kd, Dc, TK.tk_sub(s12, t3q23), TK.tk_sub(bmD["A2"], b2s[ix]))),
                                   TK.tk_mul(P, Kd, Dc, TK.tk_mul(P, Kd, Dc, bmD["A2"], bmD["t3"]),
                                             TK.tk_mul(P, Kd, Dc, TK.tk_sub(s13h, q23h), TK.tk_sub(one, TK.tk_mul(P, Kd, Dc, oms[iy], bmD["t4"])))))
                    n5 = TK.tk_add(TK.tk_mul(P, Kd, Dc, TK.tk_sub(one, bmD["A2"]), s12),
                                   TK.tk_mul(P, Kd, Dc, bmD["t3"],
                                             TK.tk_sub(TK.tk_mul(P, Kd, Dc, TK.tk_mul(P, Kd, Dc, bmD["A2"], TK.tk_add(one, bmD["t2"])), s13h),
                                                       TK.tk_mul(P, Kd, Dc, TK.tk_add(one, TK.tk_mul(P, Kd, Dc, bmD["A2"], bmD["t2"])), q23h))))
                    if not (G.cb_nz(to_cb_xy(P, Dc, ew)) or G.cb_nz(to_cb_xy(P, Dc, n5))):
                        return None
    return dict(p12=p12_cands, p13=p13_cands, p23=p23_cands)

# ---------------------------------------------------------------------------
# 4. Exact 120-Root Finder + Newton Polish for Case 1 (XY and XT)
# ---------------------------------------------------------------------------
def eval_ew_num(chart, bn, s, v, u12, u13, u23):
    if chart == "XY":
        x, y = bn["x"], bn["y"]
        return (y * s * (v**3 * u12**3 - y**3 * u23**3) * (x**4 * s**2 - v**2)
                - x * (v**3 * u13**3 - x**3 * s**3 * u23**3) * (y**4 - v**2))
    else:
        x, t = bn["x"], bn["t"]
        return (s * (v**3 * u12**3 - t**3 * u23**3) * (x**4 * s**2 - v**2)
                - x * t**3 * (v**3 * u13**3 - x**3 * s**3 * u23**3) * (1 - t**4 * v**2))

def eval_ew_deriv_num(chart, bn, s, v, u12, u13, u23):
    A2, mu2 = bn["A2"], bn["mu2"]
    dv = -(mu2 * A2 * s**2) / (v**2)
    if chart == "XY":
        x, y, A3 = bn["x"], bn["y"], bn["A3"]
        dT12 = -(1 - A2) * (2 * A2 * s - 2 * v * dv)
        dT13 = (1 - A3) * (2 * v * dv)
        dT23 = -(A2 - A3) * (2 * A2 * s)
        du12 = -0.5 * u12**3 * dT12
        du13 = -0.5 * u13**3 * dT13
        du23 = -0.5 * u23**3 * dT23
        P1 = v**3 * u12**3 - y**3 * u23**3
        dP1 = 3 * v**2 * dv * u12**3 + 3 * v**3 * u12**2 * du12 - 3 * y**3 * u23**2 * du23
        Q1 = x**4 * s**2 - v**2; dQ1 = 2 * x**4 * s - 2 * v * dv
        dT1 = y * (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1))
        P2 = v**3 * u13**3 - x**3 * s**3 * u23**3
        dP2 = 3 * v**2 * dv * u13**3 + 3 * v**3 * u13**2 * du13 - x**3 * (3 * s**2 * u23**3 + 3 * s**3 * u23**2 * du23)
        Q2 = y**4 - v**2; dQ2 = -2 * v * dv
        dT2 = x * (dP2 * Q2 + P2 * dQ2)
        return dT1 - dT2
    else:
        x, t = bn["x"], bn["t"]
        dT12 = -(1 - A2) * (2 * A2 * s - 2 * v * dv)
        dT13 = (1 + t**2) * t**2 * (2 * v * dv)
        dT23 = -(1 + A2 * t**2) * (A2 * t**2) * (2 * s)
        du12 = -0.5 * u12**3 * dT12
        du13 = -0.5 * u13**3 * dT13
        du23 = -0.5 * u23**3 * dT23
        P1 = v**3 * u12**3 - t**3 * u23**3
        dP1 = 3 * v**2 * dv * u12**3 + 3 * v**3 * u12**2 * du12 - 3 * t**3 * u23**2 * du23
        Q1 = x**4 * s**2 - v**2; dQ1 = 2 * x**4 * s - 2 * v * dv
        dT1 = P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)
        P2 = v**3 * u13**3 - x**3 * s**3 * u23**3
        dP2 = 3 * v**2 * dv * u13**3 + 3 * v**3 * u13**2 * du13 - x**3 * (3 * s**2 * u23**3 + 3 * s**3 * u23**2 * du23)
        Q2 = 1 - t**4 * v**2; dQ2 = -2 * t**4 * v * dv
        dT2 = x * t**3 * (dP2 * Q2 + P2 * dQ2)
        return dT1 - dT2

def cont_root_branch(chart, bn, s, v_prev, u12_prev, u13_prev, u23_prev):
    """Continue (v, u12, u13, u23) continuously to `s`."""
    rho = bn["mu3h"] - bn["mu2"] * bn["A2"] * s**3
    vc = mp.cbrt(rho)
    w1 = mp.exp(2j * mp.pi / 3)
    v = min((vc, w1 * vc, w1 * w1 * vc), key=lambda z: abs(z - v_prev))
    if chart == "XY":
        A2, A3 = bn["A2"], bn["A3"]
        T12 = -(1 - A2) * (A2 * s**2 - v**2)
        T13 = -(1 - A3) * (A3 - v**2)
        T23 = (A2 - A3) * (A3 - A2 * s**2)
    else:
        A2, t = bn["A2"], bn["t"]
        T12 = -(1 - A2) * (A2 * s**2 - v**2)
        T13 = (1 + t**2) * (1 + t**2 * v**2)
        T23 = -(1 + A2 * t**2) * (1 + A2 * t**2 * s**2)
    def pick_r(T, prev):
        r = 1 / mp.sqrt(T)
        return r if abs(r - prev) <= abs(-r - prev) else -r
    return v, pick_r(T12, u12_prev), pick_r(T13, u13_prev), pick_r(T23, u23_prev)

def polish_root_c1(chart, bn, rt, steps=8):
    s, v, u12, u13, u23 = rt
    for _ in range(steps):
        v, u12, u13, u23 = cont_root_branch(chart, bn, s, v, u12, u13, u23)
        f = eval_ew_num(chart, bn, s, v, u12, u13, u23)
        df = eval_ew_deriv_num(chart, bn, s, v, u12, u13, u23)
        if df == 0: break
        ds = f / df
        s = s - ds
        if abs(ds) < mp.mpf("1e-50"):
            break
    v, u12, u13, u23 = cont_root_branch(chart, bn, s, v, u12, u13, u23)
    return (s, v, u12, u13, u23)

def main_homog_c1_xt(x, t, mu2, mu3h, s, v):
    """Exact degree-120 homogenized polynomial in `(s, v)` (rescaled by `t^32` so O(1) even for small `t`!)."""
    A2 = -x * x
    A3 = -mp.mpf(1) / (t * t)
    mu3 = (t * t) * mu3h
    return E.main_homog_val(A2, A3, mu2, mu3, s, v) * (t ** 32)

def find_all_120_roots_c1(chart, c1, c2):
    """Exact 120-root finder for Case 1 (XY or XT), returning polished `(s, v, u12, u13, u23)` tuples."""
    with mp.workdps(180):
        bn = base_num_c1(chart, c1, c2)
        x, t, mu2, mu3h, A2 = bn["x"], bn["t"], bn["mu2"], bn["mu3h"], bn["A2"]
        w1 = mp.exp(2j * mp.pi / 3)
        Nfft = 128
        s_roots = None
        for R_str in ("1.0", "0.83", "1.17", "0.67"):
            R = mp.mpf(R_str)
            pts = [R * mp.exp(2j * mp.pi * k / Nfft) for k in range(Nfft)]
            vals = []
            for sk in pts:
                rho = mu3h - mu2 * A2 * sk**3
                v0 = mp.cbrt(rho)
                nv = (main_homog_c1_xt(x, t, mu2, mu3h, sk, v0) *
                      main_homog_c1_xt(x, t, mu2, mu3h, sk, w1 * v0) *
                      main_homog_c1_xt(x, t, mu2, mu3h, sk, w1 * w1 * v0))
                vals.append(nv)
            coeffs = [sum(vals[k] * (pts[k]**(-j)) for k in range(Nfft)) / Nfft for j in range(121)]
            p_desc = list(reversed(coeffs))
            try:
                s_roots = mp.polyroots(p_desc, maxsteps=2500, extraprec=140)
                break
            except mp.libmp.libhyper.NoConvergence:
                continue
        assert s_roots is not None and len(s_roots) == 120, f"polyroots failed at ({c1}, {c2})"
        out = []
        for s in s_roots:
            rho = mu3h - mu2 * A2 * s**3
            v0 = mp.cbrt(rho)
            best_rt = None
            best_res = mp.mpf("1e99")
            for vv in (v0, w1 * v0, w1 * w1 * v0):
                if chart == "XY":
                    A3 = bn["A3"]
                    T12 = -(1 - A2) * (A2 * s**2 - vv**2)
                    T13 = -(1 - A3) * (A3 - vv**2)
                    T23 = (A2 - A3) * (A3 - A2 * s**2)
                else:
                    T12 = -(1 - A2) * (A2 * s**2 - vv**2)
                    T13 = (1 + t**2) * (1 + t**2 * vv**2)
                    T23 = -(1 + A2 * t**2) * (1 + A2 * t**2 * s**2)
                r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
                for s12 in (1, -1):
                    for s13 in (1, -1):
                        res = abs(eval_ew_num(chart, bn, s, vv, s12 * r12, s13 * r13, r23))
                        if res < best_res:
                            best_res = res
                            best_rt = (s, vv, s12 * r12, s13 * r13, r23)
            out.append(polish_root_c1(chart, bn, best_rt, steps=8))
    return out

for _d in range(K + 1):
    for _j in range(_d + 1):
        pass
# Use `G.GRID` and `G.V_INV` (28-point Chebyshev-like exact Vandermonde inverse for degree K=6!)
PINV_F = [[float(G.PINV[i, j]) for j in range(len(G.GRID))] for i in range(len(G.MONO))]
GRID_F = [(float(u), float(v)) for (u, v) in G.GRID]
W1_F = complex(-0.5, math.sqrt(3.0) / 2.0)

def _cbrt_f(z):
    r = abs(z)
    if r == 0.0: return 0j
    ang = math.atan2(z.imag, z.real)
    return (r ** (1.0 / 3.0)) * complex(math.cos(ang / 3.0), math.sin(ang / 3.0))

def _sqrt_f(z):
    r = abs(z)
    if r == 0.0: return 0j
    ang = math.atan2(z.imag, z.real)
    return math.sqrt(r) * complex(math.cos(ang * 0.5), math.sin(ang * 0.5))

def _base_f_c1(chart, c1, c2):
    x = float(c1)
    if chart == "XY":
        y = float(c2); t = 1.0 / y
        A2 = -x * x; A3 = -y * y; den = y**3 - x**3
        mu2 = -x * (1.0 + y**3) / den; mu3 = y * (1.0 + x**3) / den; mu3h = mu3 / (t * t)
    else:
        t = float(c2); y = (1.0 / t) if t != 0.0 else 0.0
        A2 = -x * x; A3 = (-1.0 / (t * t)) if t != 0.0 else 0.0; den = 1.0 - (x**3) * (t**3)
        mu2 = -x * (1.0 + t**3) / den; mu3h = (1.0 + x**3) / den
    return (x, y, t, A2, A3, mu2, mu3h)

def _polish_root_f(chart, bf, s, v, u12, u13, u23, steps=6):
    x, y, t, A2, A3, mu2, mu3h = bf
    x3, x4 = x**3, x**4
    if chart == "XY":
        y3, y4 = y**3, y**4
        c12 = -(1.0 - A2); c13 = -(1.0 - A3); c23 = (A2 - A3)
    else:
        t2, t3, t4 = t*t, t**3, t**4
        c12 = -(1.0 - A2); c13a = 1.0 + t2; c23a = 1.0 + A2 * t2; A2t2 = A2 * t2
    for _ in range(steps):
        rho = mu3h - mu2 * A2 * (s**3)
        vc = _cbrt_f(rho)
        v1, v2, v3 = vc, W1_F * vc, (W1_F * W1_F) * vc
        d1, d2, d3 = abs(v1 - v), abs(v2 - v), abs(v3 - v)
        v = v1 if (d1 <= d2 and d1 <= d3) else (v2 if d2 <= d3 else v3)
        s2, s3 = s*s, s**3
        vv2, vv3 = v*v, v**3
        if chart == "XY":
            T12 = c12 * (A2 * s2 - vv2)
            T13 = c13 * (A3 - vv2)
            T23 = c23 * (A3 - A2 * s2)
        else:
            T12 = c12 * (A2 * s2 - vv2)
            T13 = c13a * (1.0 + t2 * vv2)
            T23 = -(c23a * (1.0 + A2t2 * s2))
        r12 = 1.0 / _sqrt_f(T12); u12 = r12 if abs(r12 - u12) <= abs(-r12 - u12) else -r12
        r13 = 1.0 / _sqrt_f(T13); u13 = r13 if abs(r13 - u13) <= abs(-r13 - u13) else -r13
        r23 = 1.0 / _sqrt_f(T23); u23 = r23 if abs(r23 - u23) <= abs(-r23 - u23) else -r23
        u12_2, u13_2, u23_2 = u12*u12, u13*u13, u23*u23
        u12_3, u13_3, u23_3 = u12*u12_2, u13*u13_2, u23*u23_2
        dv = -(mu2 * A2 * s2) / vv2
        if chart == "XY":
            P1 = vv3 * u12_3 - y3 * u23_3; Q1 = x4 * s2 - vv2
            P2 = vv3 * u13_3 - x3 * s3 * u23_3; Q2 = y4 - vv2
            f = y * s * P1 * Q1 - x * P2 * Q2
            dT12 = c12 * (2.0 * A2 * s - 2.0 * v * dv)
            dT13 = -c13 * (2.0 * v * dv)
            dT23 = -c23 * (2.0 * A2 * s)
            du12 = -0.5 * u12_3 * dT12; du13 = -0.5 * u13_3 * dT13; du23 = -0.5 * u23_3 * dT23
            dP1 = 3.0 * vv2 * dv * u12_3 + 3.0 * vv3 * u12_2 * du12 - 3.0 * y3 * u23_2 * du23
            dQ1 = 2.0 * x4 * s - 2.0 * v * dv
            dP2 = 3.0 * vv2 * dv * u13_3 + 3.0 * vv3 * u13_2 * du13 - x3 * (3.0 * s2 * u23_3 + 3.0 * s3 * u23_2 * du23)
            dQ2 = -2.0 * v * dv
            df = y * (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)) - x * (dP2 * Q2 + P2 * dQ2)
        else:
            P1 = vv3 * u12_3 - t3 * u23_3; Q1 = x4 * s2 - vv2
            P2 = vv3 * u13_3 - x3 * s3 * u23_3; Q2 = 1.0 - t4 * vv2
            f = s * P1 * Q1 - x * t3 * P2 * Q2
            dT12 = c12 * (2.0 * A2 * s - 2.0 * v * dv)
            dT13 = c13a * t2 * (2.0 * v * dv)
            dT23 = -c23a * A2t2 * (2.0 * s)
            du12 = -0.5 * u12_3 * dT12; du13 = -0.5 * u13_3 * dT13; du23 = -0.5 * u23_3 * dT23
            dP1 = 3.0 * vv2 * dv * u12_3 + 3.0 * vv3 * u12_2 * du12 - 3.0 * t3 * u23_2 * du23
            dQ1 = 2.0 * x4 * s - 2.0 * v * dv
            dP2 = 3.0 * vv2 * dv * u13_3 + 3.0 * vv3 * u13_2 * du13 - x3 * (3.0 * s2 * u23_3 + 3.0 * s3 * u23_2 * du23)
            dQ2 = -2.0 * t4 * v * dv
            df = (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)) - x * t3 * (dP2 * Q2 + P2 * dQ2)
        if df == 0j: break
        ds = f / df
        cap = 0.05 * (1.0 + abs(s))
        if abs(ds) > cap:
            ds = ds * (cap / abs(ds))
        s = s - ds
        if abs(ds) < 1e-14 * (1.0 + abs(s)):
            break
    return (s, v, u12, u13, u23)

def fit_sC_c1(chart, c1, c2, r1, r2, rt, bf_grid):
    """Fast C-double Chebyshev Taylor fit of `sC(X, Y)` with 2-step damped continuation + residual guard."""
    n_pts = len(GRID_F)
    per = [None] * n_pts
    per[0] = (complex(rt[0]), complex(rt[1]), complex(rt[2]), complex(rt[3]), complex(rt[4]))
    c1_f, c2_f, r1_f, r2_f = float(c1), float(c2), float(r1), float(r2)
    for gi in range(1, n_pts):
        gu, gv = GRID_F[gi]
        jn = min(range(gi), key=lambda j: (GRID_F[j][0] - gu) ** 2 + (GRID_F[j][1] - gv) ** 2)
        ju, jv = GRID_F[jn]
        cur = per[jn]
        # 2-step damped homotopy from (ju, jv) -> (gu, gv) prevents branch-cut flips near T23=0!
        for frac in (0.5, 1.0):
            bf_m = bf_grid[gi] if frac == 1.0 else _base_f_c1(chart, c1_f + (ju + frac*(gu - ju))*r1_f, c2_f + (jv + frac*(gv - jv))*r2_f)
            cur = _polish_root_f(chart, bf_m, cur[0], cur[1], cur[2], cur[3], cur[4], steps=8)
        per[gi] = cur
    vals = [p[0] for p in per]
    co = []
    idx = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1):
            i = d - j
            if d == 0:
                row.append(E.pt_of_mpc(rt[0]))
            else:
                prow = PINV_F[idx]
                c_val = sum(prow[k] * vals[k] for k in range(n_pts)) / ((r1_f ** i) * (r2_f ** j))
                row.append(E.pt_of_mpc(mp.mpc(c_val.real, c_val.imag)))
            idx += 1
        co.append(row)
    return (co, [], 0)

# ---------------------------------------------------------------------------
# 6. Per-Class & Per-Leaf Certifier (100% Exact Mirror of Lean Checkers)
# ---------------------------------------------------------------------------
def tk_re_only(f):
    """Strip imaginary components of all coefficients of a Taylor model `f` (for real-root `tkAllReal`)."""
    return ([[(a[0], a[1], 0, 0) for a in row] for row in f[0]], [], 0)

def tk_all_real(f):
    return f[1] == [] and f[2] == 0 and all(a[2] == a[3] for row in f[0] for a in row)

def eval_SpotNum_xy(Kv, Dc, bm, s, v, u12, u13, u23):
    n3 = G.eval_N3h(Kv, Dc, bm, s, v)
    n5 = G.eval_N5h(Kv, Dc, bm, s, v, u12, u13, u23)
    p12 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["a2"], s), u12)
    p13 = TK.tk_mul(P, Kv, Dc, bm["a3"], u13)
    p23v = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["a2"], bm["a3"]), s), u23)
    sum1 = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu2"], v), p12),
                               TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu3"], v), p13)),
                     TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu2"], bm["mu3"]), p23v))
    sum2 = TK.tk_add(TK.tk_add(v, TK.tk_mul(P, Kv, Dc, bm["mu2"], s)), bm["mu3"])
    return TK.tk_add(TK.tk_mul(P, Kv, Dc, n3, sum1), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu3"], n5), sum2))

def eval_SpotNum_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    n3 = eval_N3_xt(Kv, Dc, bm, s, v)
    n5 = eval_N5_xt(Kv, Dc, bm, s, v, u12, u13h, u23h)
    p12 = TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], s), u12)
    mu3t3 = TK.tk_mul(P, Kv, Dc, bm["mu3h"], bm["t3"])
    sum1 = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu2"], v), p12),
                               TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, mu3t3, v), u13h)),
                     TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu2"], mu3t3),
                               TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["x"], s), u23h)))
    mu3 = TK.tk_mul(P, Kv, Dc, bm["t2"], bm["mu3h"])
    sum2 = TK.tk_add(TK.tk_add(v, TK.tk_mul(P, Kv, Dc, bm["mu2"], s)), mu3)
    return TK.tk_add(TK.tk_mul(P, Kv, Dc, n3, sum1), TK.tk_mul(P, Kv, Dc, TK.tk_mul(P, Kv, Dc, bm["mu3h"], n5), sum2))

def eval_E3dRed_xy(Kv, Dc, bm, s, v, u12, u13, u23):
    one = TK.tk_cst(P, False, 1)
    n3 = G.eval_N3h(Kv, Dc, bm, s, v)
    s2 = G.tk_sq(Kv, Dc, s); v2 = G.tk_sq(Kv, Dc, v); v3 = G.tk_cube(Kv, Dc, v)
    a2_3 = G.tk_cube(Kv, Dc, bm["a2"]); a3_3 = G.tk_cube(Kv, Dc, bm["a3"])
    u12_3 = G.tk_cube(Kv, Dc, u12); u13_3 = G.tk_cube(Kv, Dc, u13); u23_3 = G.tk_cube(Kv, Dc, u23)
    mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
    C1h = TK.tk_add(TK.tk_add(mul(bm["w1"], s2), mul(bm["w2"], v2)), mul(bm["w3"], mul(s2, v2)))
    t1 = mul(mul(n3, mul(bm["w2"], TK.tk_sub(one, bm["A2"]))), mul(a2_3, u12_3))
    t2 = mul(mul(bm["w3"], mul(bm["A2"], TK.tk_sub(one, bm["A3"]))), mul(a3_3, u13_3))
    t3 = mul(bm["w3"], TK.tk_add(
        mul(mul(bm["A3"], TK.tk_sub(bm["A2"], one)), mul(v3, mul(a2_3, u12_3))),
        mul(TK.tk_sub(bm["A3"], bm["A2"]), mul(mul(a2_3, a3_3), u23_3))))
    Z1red = TK.tk_add(TK.tk_add(t1, t2), t3)
    return mul(mul(G.tk_cube(Kv, Dc, C1h), G.tk_sq(Kv, Dc, Z1red)), G.tk_sq(Kv, Dc, G.tk_conj(n3)))

def eval_E3dRed_xt(Kv, Dc, bm, s, v, u12, u13h, u23h):
    one = TK.tk_cst(P, False, 1)
    n3 = eval_N3_xt(Kv, Dc, bm, s, v)
    s2 = G.tk_sq(Kv, Dc, s); v2 = G.tk_sq(Kv, Dc, v); v3 = G.tk_cube(Kv, Dc, v)
    x3 = G.tk_cube(Kv, Dc, bm["x"]); w3 = TK.tk_mul(P, Kv, Dc, bm["t2"], bm["w3h"])
    u12_3 = G.tk_cube(Kv, Dc, u12); u13_3 = G.tk_cube(Kv, Dc, u13h); u23_3 = G.tk_cube(Kv, Dc, u23h)
    mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
    C1h = TK.tk_add(TK.tk_add(mul(bm["w1"], s2), mul(bm["w2"], v2)), mul(w3, mul(s2, v2)))
    t1 = mul(mul(n3, mul(bm["w2"], TK.tk_sub(one, bm["A2"]))), mul(x3, u12_3))
    t2 = mul(mul(bm["w3h"], TK.tk_sub(one, bm["A2"])), mul(v3, mul(x3, u12_3)))
    t3 = mul(mul(bm["w3h"], bm["t3"]), TK.tk_sub(
        mul(mul(bm["A2"], TK.tk_add(one, bm["t2"])), u13_3),
        mul(TK.tk_add(one, mul(bm["A2"], bm["t2"])), mul(x3, u23_3))))
    Z1red = TK.tk_add(TK.tk_add(t1, t2), t3)
    return mul(mul(G.tk_cube(Kv, Dc, C1h), G.tk_sq(Kv, Dc, Z1red)), G.tk_sq(Kv, Dc, G.tk_conj(n3)))

def build_c1_class_cert(chart, Kd, Dc, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid):
    s0, v0, u12_0, u13_0, u23_0 = rt
    is_real_rt = (abs(s0.imag) < mp.mpf("1e-10") and abs(v0.imag) < mp.mpf("1e-10") and
                  abs(u12_0.imag) < mp.mpf("1e-10") and abs(u13_0.imag) < mp.mpf("1e-10") and abs(u23_0.imag) < mp.mpf("1e-10"))
    sC = fit_sC_c1(chart, c1, c2, r1, r2, rt, bf_grid)
    if is_real_rt:
        sC = tk_re_only(sC)
    if chart == "XY":
        ev_rho = lambda Kv, s: G.eval_rhoS(Kv, Dc, bm if Kv == K else bmD, s)
        ev_T12 = lambda Kv, s, v: eval_T12_c1xy(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_T13 = lambda Kv, v: eval_T13_c1xy(Kv, Dc, bm if Kv == K else bmD, v)
        ev_T23 = lambda Kv, s: eval_T23_c1xy(Kv, Dc, bm if Kv == K else bmD, s)
        ev_Ew = lambda Kv, s, v, a, b, c: G.eval_EwClean(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_Sl = lambda Kv, s, v, a, b, c: eval_EwSlope_c1xy(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_N3 = lambda Kv, s, v: G.eval_N3h(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_N5 = lambda Kv, s, v, a, b, c: G.eval_N5h(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_DN = lambda Kv, s, v: G.eval_DeltaNh(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_Z1 = lambda Kv, s, v, a, b, c: G.eval_Z1nh(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
    else:
        ev_rho = lambda Kv, s: eval_rho_xt(Kv, Dc, bm if Kv == K else bmD, s)
        ev_T12 = lambda Kv, s, v: eval_T12_xt(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_T13 = lambda Kv, v: eval_T13_xt(Kv, Dc, bm if Kv == K else bmD, v)
        ev_T23 = lambda Kv, s: eval_T23_xt(Kv, Dc, bm if Kv == K else bmD, s)
        ev_Ew = lambda Kv, s, v, a, b, c: eval_Ew_xt(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_Sl = lambda Kv, s, v, a, b, c: eval_EwSlope_xt(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_N3 = lambda Kv, s, v: eval_N3_xt(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_N5 = lambda Kv, s, v, a, b, c: eval_N5_xt(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)
        ev_DN = lambda Kv, s, v: eval_DeltaN_xt(Kv, Dc, bm if Kv == K else bmD, s, v)
        ev_Z1 = lambda Kv, s, v, a, b, c: eval_Z1_xt(Kv, Dc, bm if Kv == K else bmD, s, v, a, b, c)

    vCand = G.make_cbrt_cand(K, ev_rho(K, sC), v0)
    if is_real_rt: vCand = tk_re_only(vCand)
    vC = G.cert_cbrt(K, Dc, ev_rho(K, sC), vCand)
    if vC is None: return None, "vC"
    u12Cand = G.make_rsqrt_cand(K, ev_T12(K, sC, vC), u12_0)
    u13Cand = G.make_rsqrt_cand(K, ev_T13(K, vC), u13_0)
    u23Cand = G.make_rsqrt_cand(K, ev_T23(K, sC), u23_0)
    if is_real_rt:
        u12Cand = tk_re_only(u12Cand); u13Cand = tk_re_only(u13Cand); u23Cand = tk_re_only(u23Cand)
    u12C = G.cert_rsqrt(K, Dc, ev_T12(K, sC, vC), u12Cand)
    u13C = G.cert_rsqrt(K, Dc, ev_T13(K, vC), u13Cand)
    u23C = G.cert_rsqrt(K, Dc, ev_T23(K, sC), u23Cand)
    if None in (u12C, u13C, u23C): return None, "uC"
    ewC = ev_Ew(K, sC, vC, u12C, u13C, u23C)
    dEw_c = ev_Sl(K, sC, vC, u12C, u13C, u23C)
    if dEw_c is None: return None, "dEw_c"
    aInv_full = G.make_inv_cand(K, Dc, dEw_c)
    aInv = (aInv_full[0][:Kd + 1], [], 0)
    aEw_tr = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_mul(P, K, Dc, aInv, ewC)))
    aEw_fl = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_mul(P, K, Dc, aInv_full, ewC)))
    if aEw_tr > 2 * aEw_fl + 1000:
        aInv = aInv_full; aEw = aEw_fl
    else:
        aEw = aEw_tr
    aD = G.drop_order(Kd, Dc, aInv)
    chosen = None
    for mult in (2, 4, 8, 20, 60):
        radS = max(aEw * mult + 100, G.fx(mp.mpf("1e-28")))
        sBox = (sC[0], [], radS)
        vB = G.cert_cbrt(K, Dc, ev_rho(K, sBox), vCand)
        if vB is None: continue
        u12B = G.cert_rsqrt(K, Dc, ev_T12(K, sBox, vB), u12Cand)
        u13B = G.cert_rsqrt(K, Dc, ev_T13(K, vB), u13Cand)
        u23B = G.cert_rsqrt(K, Dc, ev_T23(K, sBox), u23Cand)
        if None in (u12B, u13B, u23B): continue
        sD = G.drop_order(Kd, Dc, sBox); vD = G.drop_order(Kd, Dc, vB)
        u12D = G.drop_order(Kd, Dc, u12B); u13D = G.drop_order(Kd, Dc, u13B); u23D = G.drop_order(Kd, Dc, u23B)
        dEwB = ev_Sl(Kd, sD, vD, u12D, u13D, u23D)
        if dEwB is None: continue
        kLip = G.cb_up(TK.tk_toCB(P, Dc, TK.tk_sub(TK.tk_cst(P, False, 1), TK.tk_mul(P, Kd, Dc, aD, dEwB))))
        if kLip < ONE and aEw + G.cdivP(P, kLip * radS) <= radS:
            chosen = (radS, sBox, vB, sD, vD, u12D, u13D, u23D)
            break
    if chosen is None: return None, "kraw"
    radS, sBox, vB, sD, vD, u12D, u13D, u23D = chosen

    # Minimal non-degeneracy checks (`okNz`: ONLY `s != 0` and `v != 0` via `pfaff_ewClean_to_main_zero_any_c1`!)
    for xchk in (sD, vD):
        if not G.cb_nz(to_cb_xy(P, Dc, xchk)): return None, "okNz"
    n3 = ev_N3(Kd, sD, vD)
    n5 = ev_N5(Kd, sD, vD, u12D, u13D, u23D)
    n5n3c = TK.tk_mul(P, Kd, Dc, n5, G.tk_conj(n3))
    realOK = (tk_all_real(sC) and tk_all_real(vCand) and
              tk_all_real(u12Cand) and tk_all_real(u13Cand) and tk_all_real(u23Cand))

    # Other-11 check (`checkOther11C1` / `checkOther11XT` with `ew != 0 || Im(N5 * conj N3) != 0`!)
    n3c_o11 = G.tk_conj(n3)
    def chk_o11(vv, uu12, uu13):
        if G.cb_nz(to_cb_xy(P, Dc, ev_Ew(Kd, sD, vv, uu12, uu13, u23D))):
            return True
        return G.cb_imNz(to_cb_xy(P, Dc, TK.tk_mul(P, Kd, Dc, ev_N5(Kd, sD, vv, uu12, uu13, u23D), n3c_o11)))

    for a, b in ((u12D, TK.tk_neg(u13D)), (TK.tk_neg(u12D), u13D), (TK.tk_neg(u12D), TK.tk_neg(u13D))):
        if not chk_o11(vD, a, b):
            return None, "o11_m0"
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    oc = {}
    for m_idx, (omT, omC) in ((1, (omgT, W1C)), (2, (omg2T, W1C * W1C))):
        vm = TK.tk_mul(P, Kd, Dc, omT, vD); vm_n = omC * v0
        if chart == "XY":
            A2n, A3n = bn0["A2"], bn0["A3"]
            t12n = -(1 - A2n) * (A2n * s0**2 - vm_n**2)
            t13n = -(1 - A3n) * (A3n - vm_n**2)
        else:
            A2n, tn = bn0["A2"], bn0["t"]
            t12n = -(1 - A2n) * (A2n * s0**2 - vm_n**2)
            t13n = (1 + tn**2) * (1 + tn**2 * vm_n**2)
        c12 = G.make_rsqrt_cand(Kd, ev_T12(Kd, sD, vm), 1 / mp.sqrt(t12n))
        c13 = G.make_rsqrt_cand(Kd, ev_T13(Kd, vm), 1 / mp.sqrt(t13n))
        a12 = G.cert_rsqrt(Kd, Dc, ev_T12(Kd, sD, vm), c12)
        a13 = G.cert_rsqrt(Kd, Dc, ev_T13(Kd, vm), c13)
        if a12 is None or a13 is None: return None, f"o11_m{m_idx}_rsqrt"
        for s12 in (a12, TK.tk_neg(a12)):
            for s13 in (a13, TK.tk_neg(a13)):
                if not chk_o11(vm, s12, s13):
                    return None, f"o11_m{m_idx}_ew"
        oc[f"u12_m{m_idx}"] = c12; oc[f"u13_m{m_idx}"] = c13

    # Sign kills (`checkC1SignKill` / `checkC1XTSignKill`):
    # 1. Try `imNegSV` FIRST (kills ~58 / 120 roots in 1 step!)
    invVCand = G.make_inv_cand(Kd, Dc, vD)
    iv = G.cert_inv(Kd, Dc, vD, invVCand)
    if iv is not None and cb_im_neg(to_cb_xy(P, Dc, TK.tk_mul(P, Kd, Dc, sD, iv))):
        kp = ("imNegSV", invVCand)
        kn = ("imNegSV", invVCand)
    else:
        def pick_kill(u12s, u13s, u23s, n53s):
            if realOK:
                spot = eval_SpotNum_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s) if chart == "XY" else eval_SpotNum_xt(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
                if G.cb_nz(to_cb_xy(P, Dc, spot)):
                    return ("realUnique",)
            if chart == "XY":
                if G.cb_imNz(TK.tk_toCB(P, Dc, n53s)): return ("std", ("imNzN5N3",))
                if G.cb_reNeg(TK.tk_toCB(P, Dc, n53s)): return ("std", ("reNegN5N3",))
                if G.cb_notNonnegReal(to_cb_xy(P, Dc, eval_E3dRed_xy(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
                    return ("k2_e3dRed",)
                if G.cb_notNonnegReal(TK.tk_toCB(P, Dc, G.eval_E3dDF(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
                    return ("std", ("k2_e3d",))
                if G.cb_reNeg(TK.tk_toCB(P, Dc, G.eval_PolyHolderDF(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
                    return ("std", ("k4_holder",))
                M_tm = G.eval_J5MatDF(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
                Q_tk = make_poly_Q_from_M(Kd, Dc, M_tm)
                if Q_tk is None:
                    Q_tk, _ = E.make_poly_Q_compact(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
                if Q_tk is not None: return ("std", ("k3_j5df", Q_tk))
                return None
            else:
                if G.cb_imNz(to_cb_xy(P, Dc, n53s)): return ("imNzN5N3",)
                if G.cb_reNeg(to_cb_xy(P, Dc, n53s)): return ("reNegN5N3",)
                if G.cb_notNonnegReal(to_cb_xy(P, Dc, eval_E3dRed_xt(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
                    return ("k2_e3dRed",)
                if G.cb_reNeg(to_cb_xy(P, Dc, eval_PolyHolder_xt(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s))):
                    return ("k4_holder",)
                M_tm = eval_J5Mat_xt(Kd, Dc, bmD, sD, vD, u12s, u13s, u23s)
                Q_tk = make_poly_Q_from_M(Kd, Dc, M_tm)
                if Q_tk is not None: return ("k3_j5xt", Q_tk)
                return None
        kp = pick_kill(u12D, u13D, u23D, n5n3c)
        kn = pick_kill(TK.tk_neg(u12D), TK.tk_neg(u13D), TK.tk_neg(u23D), TK.tk_neg(n5n3c))
        if kp is None or kn is None:
            return None, f"kill({kp},{kn})"

    return dict(
        sC=sC, radS=radS, aInv=aInv, vCand=vCand,
        u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
        o11=oc, killPlus=kp, killMinus=kn, _vB=vB, _sBox=sBox,
    ), "ok"

def continue_120_roots_c1(chart, c1_from, c2_from, c1_to, c2_to, parent_rts):
    """Continue 120 roots from parent box center to child box center in ~0.2s (900x faster than FFT+polyroots!)."""
    with mp.workdps(80):
        # 2-step float64 homotopy, then high-precision mpmath Newton polish!
        bf_mid = _base_f_c1(chart, 0.5 * (float(c1_from) + float(c1_to)), 0.5 * (float(c2_from) + float(c2_to)))
        bf_to = _base_f_c1(chart, float(c1_to), float(c2_to))
        bn_to = base_num_c1(chart, c1_to, c2_to)
        out = []
        for rt in parent_rts:
            cur = _polish_root_f(chart, bf_mid, complex(rt[0]), complex(rt[1]), complex(rt[2]), complex(rt[3]), complex(rt[4]), steps=6)
            cur = _polish_root_f(chart, bf_to, cur[0], cur[1], cur[2], cur[3], cur[4], steps=6)
            rt_mp = (mp.mpc(cur[0].real, cur[0].imag), mp.mpc(cur[1].real, cur[1].imag),
                     mp.mpc(cur[2].real, cur[2].imag), mp.mpc(cur[3].real, cur[3].imag), mp.mpc(cur[4].real, cur[4].imag))
            rp = polish_root_c1(chart, bn_to, rt_mp, steps=6)
            if abs(eval_ew_num(chart, bn_to, *rp)) > mp.mpf("1e-30"):
                return None
            out.append(rp)
        # Verify all 120 (s, v) pairs remain pairwise distinct!
        pts_f = [(complex(r[0]), complex(r[1])) for r in out]
        for i in range(120):
            s1, v1 = pts_f[i]
            for j in range(i + 1, 120):
                s2, v2 = pts_f[j]
                if max(abs(s1 - s2), abs(v1 - v2)) < 1e-7:
                    return None
        return out

def try_certify_c1_box(args):
    chart, c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(60):
        c1 = mp.mpf(c1_f.numerator) / c1_f.denominator
        c2 = mp.mpf(c2_f.numerator) / c2_f.denominator
        r1 = mp.mpf(r1_f.numerator) / r1_f.denominator
        r2 = mp.mpf(r2_f.numerator) / r2_f.denominator
        x0_pt = E.pt_of_mpf(c1)
        y0_pt = E.pt_of_mpf(c2)
        dx = G.fx(r1); dy = G.fx(r2)
        Dc = (dx, dy, [])
        bn0 = base_num_c1(chart, c1, c2)
        if chart == "XY":
            bm, bc = eval_base_c1xy(K, Dc, x0_pt, y0_pt, bn0)
            if bm is None: return None, "baseXY", None
            bmD = drop_base_c1xy(Kd, Dc, bm)
            if not G.cb_nz(to_cb_xy(P, Dc, TK.tk_sub(G.tk_pow4(Kd, Dc, bmD["A2"]), G.tk_sq(Kd, Dc, bmD["mu2"])))):
                return None, "okTop", None
            if not G.check_degen4(Dc, bmD):
                return None, "degen4", None
            dc = G.build_degen9(Dc, bmD, bn0)
            if dc is None: return None, "degen9", None
        else:
            bm, bc = eval_base_c1xt(K, Dc, x0_pt, y0_pt, bn0)
            if bm is None: return None, "baseXT", None
            bmD = drop_base_c1xt(Kd, Dc, bm)
            if not G.cb_nz(to_cb_xy(P, Dc, TK.tk_sub(G.tk_pow4(Kd, Dc, bmD["A2"]), G.tk_sq(Kd, Dc, bmD["mu2"])))):
                return None, "okTop", None
            if not check_degen4_xt(Kd, Dc, bmD):
                return None, "degen4XT", None
            dc = build_degen9_xt(Kd, Dc, bmD, bn0)
            if dc is None: return None, "degen9XT", None

        # Precompute fast float64 bn on Chebyshev grid for 50x faster sC fitting!
        c1_fl, c2_fl, r1_fl, r2_fl = float(c1), float(c2), float(r1), float(r2)
        bf_grid = [_base_f_c1(chart, c1_fl + gx * r1_fl, c2_fl + gy * r2_fl) for (gx, gy) in GRID_F]
        rts = None
        if parent_info is not None:
            pc1, pc2, prts = parent_info
            rts = continue_120_roots_c1(chart, pc1, pc2, c1, c2, prts)
        if rts is None:
            rts = find_all_120_roots_c1(chart, c1, c2)
        rts_pack = (c1, c2, rts)
        classes = []
        for idx, rt in enumerate(rts):
            cc, why = build_c1_class_cert(chart, Kd, Dc, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid)
            if cc is None:
                return None, f"cls{idx}_{why}", rts_pack
            classes.append(cc)

        # Pairwise `(s, v)` disjointness exact mirror of `checkC1PairwiseSVDisj` / `checkC1XTPairwiseSVDisj`!
        for i in range(120):
            b1 = classes[i]["_sBox"]
            v1 = classes[i]["_vB"]
            for j in range(i + 1, 120):
                b2 = classes[j]["_sBox"]
                if not G.cb_nz(to_cb_xy(P, Dc, TK.tk_sub(b1, b2))):
                    v2 = classes[j]["_vB"]
                    if not G.cb_nz(to_cb_xy(P, Dc, TK.tk_sub(v1, v2))):
                        return None, f"svDisj({i},{j})", rts_pack
        for c in classes:
            c.pop("_vB", None); c.pop("_sBox", None)
        return dict(chart=chart, c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f,
                    x0_pt=x0_pt, y0_pt=y0_pt, dx=dx, dy=dy,
                    bc=bc, dc=dc, classes=classes), "ok", rts_pack


# ---------------------------------------------------------------------------
# 8. Pure 7-Bit ASCII Parallel Lean 4.35.0 Module Emitter
# ---------------------------------------------------------------------------
def fmt_c1_sk(chart, sk):
    if sk[0] == "imNegSV":
        ctor = "C1SignKill.imNegSV" if chart == "XY" else "C1XTSignKill.imNegSV"
        return f"({ctor} {E.fmt_tk_c(sk[1])})"
    if sk[0] == "realUnique":
        return "C1SignKill.realUnique" if chart == "XY" else "C1XTSignKill.realUnique"
    if sk[0] == "k2_e3dRed":
        return "C1SignKill.k2_e3dRed" if chart == "XY" else "C1XTSignKill.k2_e3dRed"
    if chart == "XY":
        assert sk[0] == "std"
        return f"(C1SignKill.std {E.fmt_sk_c(sk[1])})"
    else:
        if sk[0] == "imNzN5N3": return "C1XTSignKill.imNzN5N3"
        if sk[0] == "reNegN5N3": return "C1XTSignKill.reNegN5N3"
        if sk[0] == "k4_holder": return "C1XTSignKill.k4_holder"
        if sk[0] == "k3_j5xt":
            Q = sk[1]
            qs = "[" + ",".join("[" + ",".join(E.fmt_tk_c(Q[i][j]) for j in range(5)) + "]" for i in range(5)) + "]"
            return f"(C1XTSignKill.k3_j5xt {qs})"
        raise ValueError(sk)

def fmt_c1_cls(chart, c):
    oc = c["o11"]
    o11 = f"(Other11Cert.mk {E.fmt_tk_c(oc['u12_m1'])} {E.fmt_tk_c(oc['u13_m1'])} {E.fmt_tk_c(oc['u12_m2'])} {E.fmt_tk_c(oc['u13_m2'])})"
    ctor = "C1ClassCert.mk" if chart == "XY" else "C1XTClassCert.mk"
    return (f"({ctor} {E.fmt_tk_c(c['sC'])} {c['radS']} {E.fmt_tk_c(c['aInv'])} "
            f"{E.fmt_tk_c(c['vCand'])} {E.fmt_tk_c(c['u12Cand'])} {E.fmt_tk_c(c['u13Cand'])} {E.fmt_tk_c(c['u23Cand'])} "
            f"{o11} {fmt_c1_sk(chart, c['killPlus'])} {fmt_c1_sk(chart, c['killMinus'])})")

def fmt_frac_lean(f):
    if f.denominator == 1:
        return f"({f.numerator} : Real)"
    return f"(({f.numerator} : Real) / ({f.denominator} : Real))"


