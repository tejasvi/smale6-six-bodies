"""boxes_base.py: the same integers as the Lean functions of C41PfaffOps_v1 (Taylor models of order 6, certified inverse, cube root and square root)."""
import os, sys, math, time, json
import mpmath as mp
import tk_mirror as TK
import tk6_mirror as M
from tra1_mirror import cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg, cb_notNonnegReal, cb_neg
from tra2_mirror import cdivP

def distInf(a, b):
    return max(abs((a[0] - a[1]) - (b[0] - b[1])), abs((a[2] - a[3]) - (b[2] - b[3])))

mp.mp.dps = 80
P = int(os.environ.get("DIGITS", "128"))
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

def cbv(b):
    return (mp.mpc(b[0] - b[1], b[2] - b[3]) / TWO_P, mp.mpf(b[4]) / TWO_P)

def pt_conj(a):
    return (a[0], a[1], a[3], a[2])

def pt_re(a):
    return (a[0], a[1], 0, 0)

def tk_conj(f):
    return ([[pt_conj(a) for a in row] for row in f[0]], [pt_conj(a) for a in f[1]], f[2])

def tk_re(f):
    return ([[pt_re(a) for a in row] for row in f[0]], [pt_re(a) for a in f[1]], f[2])

def tk_half():
    return ([[(1 << (P - 1), 0, 0, 0)]], [], 0)

def tk_three_half():
    return ([[(3 << (P - 1), 0, 0, 0)]], [], 0)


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

def tk_pow4(Kv, D, f):
    f2 = TK.tk_mul(P, Kv, D, f, f)
    return TK.tk_mul(P, Kv, D, f2, f2)

def tk_pow5(Kv, D, f):
    f2 = TK.tk_mul(P, Kv, D, f, f)
    return TK.tk_mul(P, Kv, D, f, TK.tk_mul(P, Kv, D, f2, f2))


def tk_normSq(Kv, D, f):
    return TK.tk_mul(P, Kv, D, f, tk_conj(f))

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

def cert_rsqrt(Kv, D, g, cand):
    c = TK.noE(cand)
    res = TK.tk_sub(TK.tk_cst(P, False, 1), TK.tk_mul(P, Kv, D, tk_sq(Kv, D, c), g))
    d = cb_up(TK.tk_toCB(P, D, res))
    if not (2 * d < ONE):
        return None
    rad = (cb_up(TK.tk_toCB(P, D, c)) * d) // (ONE - d) + 1
    cLo2 = cb_lo2(TK.tk_toCB(P, D, c))
    if not (4 * rad * rad < cLo2):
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

def make_rsqrt_cand(Kv, g, u0):
    D0 = (0, 0, [])
    p = TK.tk_ofPt(ptc(u0))
    half = tk_half()
    three = TK.tk_cst(P, False, 3)
    for _ in range(5):
        gp2 = TK.noE(TK.tk_mul(P, Kv, D0, g, tk_sq(Kv, D0, p)))
        p = TK.noE(TK.tk_mul(P, Kv, D0, half, TK.tk_mul(P, Kv, D0, p, TK.tk_sub(three, gp2))))
    return p

# Chebyshev grid for fitting moving root sC(X, Y)
NGRID = K + 3
CHEB = [mp.cos((2 * i + 1) * mp.pi / (2 * NGRID)) for i in range(NGRID)]
if NGRID % 2 == 1:
    CHEB[NGRID // 2] = mp.mpf(0)
GRID = sorted([(u, v) for u in CHEB for v in CHEB], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1]))
MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
_A = mp.matrix([[u ** a * v ** b for a, b in MONO] for u, v in GRID])
PINV = (_A.T * _A) ** -1 * _A.T


def eval_rhoS(Kv, D, bm, s):
    return TK.tk_neg(TK.tk_add(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['mu2'], bm['A2']), tk_cube(Kv, D, s)),
                               TK.tk_mul(P, Kv, D, bm['mu3'], bm['A3'])))

def eval_T12(Kv, D, bm, s, v):
    return TK.tk_mul(P, Kv, D, TK.tk_sub(TK.tk_cst(P, False, 1), bm['A2']),
                     TK.tk_sub(TK.tk_mul(P, Kv, D, bm['A2'], tk_sq(Kv, D, s)), tk_sq(Kv, D, v)))


def eval_EwClean(Kv, D, bm, s, v, u12, u13, u23):
    s2 = tk_sq(Kv, D, s); s3 = TK.tk_mul(P, Kv, D, s, s2)
    v2 = tk_sq(Kv, D, v); v3 = TK.tk_mul(P, Kv, D, v, v2)
    a2_3 = tk_cube(Kv, D, bm['a2']); a2_4 = TK.tk_mul(P, Kv, D, bm['a2'], a2_3)
    a3_3 = tk_cube(Kv, D, bm['a3']); a3_4 = TK.tk_mul(P, Kv, D, bm['a3'], a3_3)
    u12_3 = tk_cube(Kv, D, u12); u13_3 = tk_cube(Kv, D, u13); u23_3 = tk_cube(Kv, D, u23)
    t1 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['a3'], s),
                   TK.tk_mul(P, Kv, D, TK.tk_sub(TK.tk_mul(P, Kv, D, v3, u12_3), TK.tk_mul(P, Kv, D, a3_3, u23_3)),
                             TK.tk_sub(TK.tk_mul(P, Kv, D, a2_4, s2), v2)))
    t2 = TK.tk_mul(P, Kv, D, bm['a2'],
                   TK.tk_mul(P, Kv, D, TK.tk_sub(TK.tk_mul(P, Kv, D, v3, u13_3),
                                                 TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, s3, a2_3), u23_3)),
                             TK.tk_sub(a3_4, v2)))
    return TK.tk_sub(t1, t2)

def eval_N3h(Kv, D, bm, s, v):
    return TK.tk_neg(TK.tk_mul(P, Kv, D, bm['A2'], TK.tk_sub(tk_cube(Kv, D, v), tk_cube(Kv, D, s))))

def eval_N5h(Kv, D, bm, s, v, u12, u13, u23):
    v3 = tk_cube(Kv, D, v); s3 = tk_cube(Kv, D, s)
    a2_3 = tk_cube(Kv, D, bm['a2']); a3_3 = tk_cube(Kv, D, bm['a3'])
    q12h = TK.tk_mul(P, Kv, D, v3, TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, a2_3, s3), tk_cube(Kv, D, u12)))
    q13h = TK.tk_mul(P, Kv, D, v3, TK.tk_mul(P, Kv, D, a3_3, tk_cube(Kv, D, u13)))
    q23h = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, a2_3, a3_3), s3), tk_cube(Kv, D, u23))
    return TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['A2'], bm['A3']), TK.tk_sub(q12h, q13h)),
                               TK.tk_mul(P, Kv, D, bm['A2'], TK.tk_sub(q13h, q23h))),
                     TK.tk_mul(P, Kv, D, bm['A3'], TK.tk_sub(q23h, q12h)))

def eval_DeltaNh(Kv, D, bm, s, v):
    s2 = tk_sq(Kv, D, s); v2 = tk_sq(Kv, D, v); one = TK.tk_cst(P, False, 1)
    return TK.tk_sub(
        TK.tk_add(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['A2'], bm['A3']), TK.tk_sub(bm['A2'], bm['A3'])), s2),
                  TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['A2'], TK.tk_sub(one, bm['A2'])), TK.tk_mul(P, Kv, D, s2, v2))),
        TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['A3'], TK.tk_sub(one, bm['A3'])), v2))

def eval_Z1nh(Kv, D, bm, s, v, u12, u13, u23):
    n3 = eval_N3h(Kv, D, bm, s, v); n5 = eval_N5h(Kv, D, bm, s, v, u12, u13, u23); one = TK.tk_cst(P, False, 1)
    p12_3 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, tk_cube(Kv, D, bm['a2']), tk_cube(Kv, D, s)), tk_cube(Kv, D, u12))
    p13_3 = TK.tk_mul(P, Kv, D, tk_cube(Kv, D, bm['a3']), tk_cube(Kv, D, u13))
    s12 = TK.tk_add(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['w2'], TK.tk_sub(one, bm['A2'])), p12_3),
                    TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['w3'], TK.tk_sub(one, bm['A3'])), p13_3))
    return TK.tk_add(TK.tk_mul(P, Kv, D, n3, s12), TK.tk_mul(P, Kv, D, bm['w3'], n5))


def eval_E3dDF(Kv, D, bm, s, v, u12, u13, u23):
    s2 = tk_sq(Kv, D, s); v2 = tk_sq(Kv, D, v)
    C1ws = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, D, bm['w1'], s2), TK.tk_mul(P, Kv, D, bm['w2'], v2)),
                     TK.tk_mul(P, Kv, D, bm['w3'], TK.tk_mul(P, Kv, D, s2, v2)))
    sc6 = tk_sq(Kv, D, tk_cube(Kv, D, tk_conj(s)))
    n3h = eval_N3h(Kv, D, bm, s, v); n3hc = tk_conj(n3h)
    z1nh = eval_Z1nh(Kv, D, bm, s, v, u12, u13, u23)
    return TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, tk_cube(Kv, D, C1ws), sc6),
                     TK.tk_mul(P, Kv, D, tk_sq(Kv, D, z1nh), tk_sq(Kv, D, n3hc)))

def eval_PolyHolderDF(Kv, D, bm, s, v, u12, u13, u23):
    n3h = eval_N3h(Kv, D, bm, s, v); n5h = eval_N5h(Kv, D, bm, s, v, u12, u13, u23)
    Rh = tk_normSq(Kv, D, n3h)
    Qh = tk_re(TK.tk_mul(P, Kv, D, n5h, tk_conj(n3h)))
    e3re = tk_re(eval_E3dDF(Kv, D, bm, s, v, u12, u13, u23))
    sNorm12 = tk_sq(Kv, D, tk_cube(Kv, D, tk_normSq(Kv, D, s)))
    uM = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, D, bm['w1'], bm['w2']), TK.tk_mul(P, Kv, D, bm['w1'], bm['w3'])),
                   TK.tk_mul(P, Kv, D, bm['w2'], bm['w3']))
    c9 = TK.tk_cst(P, False, 9); c24 = TK.tk_cst(P, False, 24)
    w3Q = TK.tk_mul(P, Kv, D, bm['w3'], Qh)
    lhs = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, e3re, tk_cube(Kv, D, Rh)), TK.tk_add(Rh, TK.tk_mul(P, Kv, D, c9, w3Q)))
    rhsB = TK.tk_add(TK.tk_add(TK.tk_mul(P, Kv, D, uM, tk_sq(Kv, D, Rh)),
                               TK.tk_mul(P, Kv, D, c9, TK.tk_mul(P, Kv, D, Rh, w3Q))),
                     TK.tk_mul(P, Kv, D, c24, tk_sq(Kv, D, w3Q)))
    return TK.tk_sub(lhs, TK.tk_mul(P, Kv, D, sNorm12, tk_cube(Kv, D, rhsB)))

def eval_J5MatDF(Kv, D, bm, s, v, u12, u13, u23):
    n3h = eval_N3h(Kv, D, bm, s, v); n5h = eval_N5h(Kv, D, bm, s, v, u12, u13, u23)
    invN3 = TK.tk_inv(P, Kv, D, n3h); invV = TK.tk_inv(P, Kv, D, v)
    invA2s2 = TK.tk_inv(P, Kv, D, TK.tk_mul(P, Kv, D, bm['A2'], tk_sq(Kv, D, s)))
    invA3 = TK.tk_inv(P, Kv, D, bm['A3'])
    if None in (invN3, invV, invA2s2, invA3): return None
    d = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['w3'], n5h), invN3)
    v2 = tk_sq(Kv, D, v)
    b2 = TK.tk_mul(P, Kv, D, v2, invA2s2); b3 = TK.tk_mul(P, Kv, D, v2, invA3)
    p12 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['a2'], s), u12)
    p13 = TK.tk_mul(P, Kv, D, bm['a3'], u13)
    p23 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['a2'], bm['a3']), s), u23), invV)
    p25 = TK.tk_mul(P, Kv, D, s, invV); p35 = invV
    q12 = tk_cube(Kv, D, p12); q13 = tk_cube(Kv, D, p13); q23 = tk_cube(Kv, D, p23)
    q25 = tk_cube(Kv, D, p25); q35 = tk_cube(Kv, D, p35)
    one = TK.tk_cst(P, False, 1); half = tk_half(); h3 = tk_three_half()
    mul = lambda a, b: TK.tk_mul(P, Kv, D, a, b)
    add = TK.tk_add; sub = TK.tk_sub; neg = TK.tk_neg
    w1, w2, w3, A2, A3 = bm['w1'], bm['w2'], bm['w3'], bm['A2'], bm['A3']
    Z1 = add(add(mul(mul(w2, sub(one, A2)), q12), mul(mul(w3, sub(one, A3)), q13)), d)
    c12 = mul(h3, mul(tk_pow5(Kv, D, p12), tk_sq(Kv, D, sub(one, A2))))
    c13 = mul(h3, mul(tk_pow5(Kv, D, p13), tk_sq(Kv, D, sub(one, A3))))
    c15 = h3
    c23 = mul(h3, mul(tk_pow5(Kv, D, p23), tk_sq(Kv, D, sub(A2, A3))))
    c25 = mul(h3, mul(tk_pow5(Kv, D, p25), tk_sq(Kv, D, A2)))
    c35 = mul(h3, mul(tk_pow5(Kv, D, p35), tk_sq(Kv, D, A3)))
    d12 = mul(h3, mul(tk_pow5(Kv, D, p12), tk_sq(Kv, D, sub(b2, one))))
    d13 = mul(h3, mul(tk_pow5(Kv, D, p13), tk_sq(Kv, D, sub(b3, one))))
    d23 = mul(h3, mul(tk_pow5(Kv, D, p23), tk_sq(Kv, D, sub(b3, b2))))
    d25 = mul(h3, mul(tk_pow5(Kv, D, p25), tk_sq(Kv, D, b2)))
    d35 = mul(h3, mul(tk_pow5(Kv, D, p35), tk_sq(Kv, D, b3)))
    w23 = add(w2, w3)
    return [
        [neg(mul(half, mul(w2, q12))), neg(mul(half, mul(w3, q13))), add(add(mul(w2, c12), mul(w3, c13)), mul(d, c15)), neg(mul(w2, c12)), neg(mul(d, c15))],
        [add(Z1, mul(half, add(add(mul(w1, q12), mul(w3, q23)), mul(d, q25)))), neg(mul(half, mul(w3, q23))), neg(mul(w1, c12)), add(add(mul(w1, c12), mul(w3, c23)), mul(d, c25)), neg(mul(d, c25))],
        [neg(mul(half, mul(w2, q23))), add(Z1, mul(half, add(add(mul(w1, q13), mul(w2, q23)), mul(d, q35)))), neg(mul(w1, c13)), neg(mul(w2, c23)), neg(mul(d, c35))],
        [neg(mul(half, mul(w2, q25))), neg(mul(half, mul(w3, q35))), neg(mul(w1, c15)), neg(mul(w2, c25)), add(add(mul(w1, c15), mul(w2, c25)), mul(w3, c35))],
        [neg(add(add(mul(w1, d12), mul(w23, d23)), mul(d, d25))), add(add(mul(w1, d13), mul(w23, d23)), mul(d, d35)), mul(half, mul(w1, sub(q12, q13))), neg(add(Z1, mul(half, add(add(mul(w1, q12), mul(w23, q23)), mul(d, q25))))), mul(half, mul(d, sub(q25, q35)))],
    ]

def make_poly_Q_and_check_K3(Kv, D, bm, s, v, u12, u13, u23):
    M_tm = eval_J5MatDF(Kv, D, bm, s, v, u12, u13, u23)
    if M_tm is None: return None, 99.0
    Mc = mp.matrix(5, 5)
    for i in range(5):
        for j in range(5):
            Mc[i, j], _ = cbv(TK.tk_toCB(P, D, M_tm[i][j]))
    Q_c = Mc ** -1
    Q_tk = [[TK.tk_ofPt(ptc(Q_c[i, j])) for j in range(5)] for i in range(5)]
    tk0 = TK.tk_ofPt((0, 0, 0, 0))
    def mm(A, B, drop=True):
        out = [[tk0] * 5 for _ in range(5)]
        for i in range(5):
            for j in range(5):
                acc = TK.tk_mul(P, Kv, D, A[i][0], B[0][j])
                for k in range(1, 5):
                    acc = TK.tk_add(acc, TK.tk_mul(P, Kv, D, A[i][k], B[k][j]))
                out[i][j] = TK.noE(acc) if drop else acc
        return out
    M_poly = [[TK.noE(M_tm[i][j]) for j in range(5)] for i in range(5)]
    for _ in range(4):
        MQ = mm(M_poly, Q_tk, True)
        T2 = [[TK.tk_sub(TK.tk_cst(P, False, 2) if i == j else tk0, MQ[i][j]) for j in range(5)] for i in range(5)]
        Q_tk = mm(Q_tk, T2, True)
    QM = mm(Q_tk, M_tm, False)
    one = TK.tk_cst(P, False, 1)
    max_row = 0
    for i in range(5):
        rs = 0
        for j in range(5):
            diff = TK.tk_sub(one, QM[i][j]) if i == j else TK.tk_neg(QM[i][j])
            rs += cb_up(TK.tk_toCB(P, D, diff))
        max_row = max(max_row, rs)
    return (Q_tk if max_row < ONE else None), float(mp.mpf(max_row) / TWO_P)


def build_degen9(D, bmD, bn):
    one = TK.tk_cst(P, False, 1)
    invA2 = TK.tk_inv(P, Kd, D, bmD['A2']); invA3 = TK.tk_inv(P, Kd, D, bmD['A3'])
    assert invA2 is not None and invA3 is not None
    omgT, omg2T = tk_omg(), tk_omg2()
    b2s = [invA2, TK.tk_mul(P, Kd, D, omgT, invA2), TK.tk_mul(P, Kd, D, omg2T, invA2)]
    b3s = [invA3, TK.tk_mul(P, Kd, D, omgT, invA3), TK.tk_mul(P, Kd, D, omg2T, invA3)]
    A2n, A3n = bn['A2'], bn['A3']
    p12_cands, p13_cands, p23_cands = [], [], []
    p12_ok, p13_ok = [], []
    for ix in range(3):
        b2n = (W1C ** ix) / A2n
        g12 = TK.tk_mul(P, Kd, D, TK.tk_sub(one, bmD['A2']), TK.tk_sub(one, b2s[ix]))
        c12 = make_rsqrt_cand(Kd, g12, 1 / mp.sqrt((1 - A2n) * (1 - b2n)))
        r12 = cert_rsqrt(Kd, D, g12, c12)
        assert r12 is not None, f"degen9 p12 ix={ix} failed"
        p12_cands.append(c12); p12_ok.append(r12)
    for iy in range(3):
        b3n = (W1C ** iy) / A3n
        g13 = TK.tk_mul(P, Kd, D, TK.tk_sub(one, bmD['A3']), TK.tk_sub(one, b3s[iy]))
        c13 = make_rsqrt_cand(Kd, g13, 1 / mp.sqrt((1 - A3n) * (1 - b3n)))
        r13 = cert_rsqrt(Kd, D, g13, c13)
        assert r13 is not None, f"degen9 p13 iy={iy} failed"
        p13_cands.append(c13); p13_ok.append(r13)
    for ix in range(3):
        for iy in range(3):
            b2n = (W1C ** ix) / A2n; b3n = (W1C ** iy) / A3n
            g23 = TK.tk_mul(P, Kd, D, TK.tk_sub(bmD['A2'], bmD['A3']), TK.tk_sub(b2s[ix], b3s[iy]))
            c23 = make_rsqrt_cand(Kd, g23, 1 / mp.sqrt((A2n - A3n) * (b2n - b3n)))
            r23 = cert_rsqrt(Kd, D, g23, c23)
            assert r23 is not None, f"degen9 p23 ({ix},{iy}) failed"
            p23_cands.append(c23)
            # Verify all 4 sign combos!
            q12 = tk_cube(Kd, D, p12_ok[ix]); q13 = tk_cube(Kd, D, p13_ok[iy]); q23 = tk_cube(Kd, D, r23)
            for s12 in (q12, TK.tk_neg(q12)):
                for s13 in (q13, TK.tk_neg(q13)):
                    ew = TK.tk_sub(
                        TK.tk_mul(P, Kd, D, TK.tk_mul(P, Kd, D, bmD['A3'], TK.tk_sub(s12, q23)), TK.tk_sub(bmD['A2'], b2s[ix])),
                        TK.tk_mul(P, Kd, D, TK.tk_mul(P, Kd, D, bmD['A2'], TK.tk_sub(s13, q23)), TK.tk_sub(bmD['A3'], b3s[iy])))
                    n5 = TK.tk_add(
                        TK.tk_add(TK.tk_mul(P, Kd, D, TK.tk_mul(P, Kd, D, bmD['A2'], bmD['A3']), TK.tk_sub(s12, s13)),
                                  TK.tk_mul(P, Kd, D, bmD['A2'], TK.tk_sub(s13, q23))),
                        TK.tk_mul(P, Kd, D, bmD['A3'], TK.tk_sub(q23, s12)))
                    if not (cb_nz(TK.tk_toCB(P, D, ew)) or cb_nz(TK.tk_toCB(P, D, n5))):
                        ce, re = cbv(TK.tk_toCB(P, D, ew)); cn, rn = cbv(TK.tk_toCB(P, D, n5))
                        print(f"    degen9 ({ix},{iy}) fail: ew=({float(abs(ce)):.4f},{float(re):.4f}) n5=({float(abs(cn)):.4f},{float(rn):.4f})", flush=True)
                        return None
    return dict(p12=p12_cands, p13=p13_cands, p23=p23_cands)

def check_degen4(D, bmD):
    A2_2 = tk_sq(Kd, D, bmD['A2']); A3_2 = tk_sq(Kd, D, bmD['A3'])
    t0 = TK.tk_mul(P, Kd, D, A2_2, A3_2)
    t2 = TK.tk_mul(P, Kd, D, bmD['mu2'], A3_2)
    t3 = TK.tk_mul(P, Kd, D, bmD['mu3'], A2_2)
    for k, x in enumerate((TK.tk_add(TK.tk_add(t0, t2), t3), TK.tk_sub(TK.tk_add(t0, t2), t3),
                           TK.tk_add(TK.tk_sub(t0, t2), t3), TK.tk_sub(TK.tk_sub(t0, t2), t3))):
        b = TK.tk_toCB(P, D, x)
        if not cb_nz(b):
            c, r = cbv(b)
            print(f"    degen4[{k}] fail: |c|={float(abs(c)):.4f} rad={float(r):.4f}", flush=True)
            return False
    return True


