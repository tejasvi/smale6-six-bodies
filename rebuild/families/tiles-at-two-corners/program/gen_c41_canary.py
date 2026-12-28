import os, sys, math, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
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

def tk_I():
    return ([[(0, 0, 1 << P, 0)]], [], 0)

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

def cb_rePos(b):
    return cb_reNeg(cb_neg(b))

def tk_normSq(Kv, D, f):
    return TK.tk_mul(P, Kv, D, f, tk_conj(f))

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

def make_inv_cand(Kv, D, g):
    return TK.noE(TK.invCand(P, Kv, D, g))

def make_cbrt_cand(Kv, g, u0, real_only=False):
    D0 = (0, 0, [])
    u = TK.tk_ofPt(ptr(mp.re(u0)) if real_only else ptc(u0))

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

NGRID = K + 3
CHEB = [mp.cos((2 * i + 1) * mp.pi / (2 * NGRID)) for i in range(NGRID)]
if NGRID % 2 == 1:
    CHEB[NGRID // 2] = mp.mpf(0)
GRID = sorted([(u, v) for u in CHEB for v in CHEB], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1]))
MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
_A = mp.matrix([[u ** a * v ** b for a, b in MONO] for u, v in GRID])
PINV = (_A.T * _A) ** -1 * _A.T

def fit_tk(vals, h):
    c = PINV * mp.matrix(vals)
    rows = []
    k = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1):
            row.append(ptc(c[k] / (h ** d)))
            k += 1
        rows.append(row)
    return (rows, [], 0)

def base_uv_num(u, v, sg3):
    R2 = u * u + v * v
    N1 = R2 * R2 - u
    N2 = R2 * (1 - u * R2)
    Qf = 1 - 2 * u * R2 + R2 ** 3
    su = -u if not sg3 else u
    N3 = mp.cbrt(su * v * v * Qf * Qf)
    S = N1 + N2 + N3
    w1, w2, w3 = N1 / S, N2 / S, N3 / S
    mu2, mu3 = N2 / N1, N3 / N1
    a2 = mp.mpc(u, v)
    A2 = a2 * a2
    A3 = -(N1 + N2 * A2) / N3
    a3 = -(N3 * a2) / (N1 * a2 + N2)
    return dict(u=u, v=v, N1=N1, N2=N2, N3=N3, w1=w1, w2=w2, w3=w3, mu2=mu2, mu3=mu3, a2=a2, a3=a3, A2=A2, A3=A3, sg3=sg3)

def base_tv_num(t, v, sg3):
    u = t ** 3 if sg3 else -(t ** 3)
    d = base_uv_num(u, v, sg3)
    Qf = 1 - 2 * u * (u * u + v * v) + (u * u + v * v) ** 3
    d['t'] = t
    d['cVQ'] = mp.cbrt(v * v * Qf * Qf)
    return d

def finish_base_models(Kv, D, sg3, a2, N1, N2, N3, bc):
    if not (cb_rePos(TK.tk_toCB(P, D, N1)) and cb_rePos(TK.tk_toCB(P, D, N2)) and cb_rePos(TK.tk_toCB(P, D, N3))):
        return None
    sumN = TK.tk_add(TK.tk_add(N1, N2), N3)
    invSum = cert_inv(Kv, D, sumN, bc['invSum'])
    if invSum is None: return None
    w1 = TK.tk_mul(P, Kv, D, N1, invSum)
    w2 = TK.tk_mul(P, Kv, D, N2, invSum)
    w3 = TK.tk_mul(P, Kv, D, N3, invSum)
    invN1 = cert_inv(Kv, D, N1, bc['invN1'])
    if invN1 is None: return None
    mu2 = TK.tk_mul(P, Kv, D, N2, invN1)
    mu3 = TK.tk_mul(P, Kv, D, N3, invN1)
    A2 = tk_sq(Kv, D, a2)
    invN3 = cert_inv(Kv, D, N3, bc['invN3'])
    if invN3 is None: return None
    A3 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_add(N1, TK.tk_mul(P, Kv, D, N2, A2)), invN3))
    denA3 = TK.tk_add(TK.tk_mul(P, Kv, D, N1, a2), N2)
    invDenA3 = cert_inv(Kv, D, denA3, bc['invDenA3'])
    if invDenA3 is None: return None
    a3 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, N3, a2), invDenA3))
    invA2 = cert_inv(Kv, D, a2, bc['invA2'])
    if invA2 is None: return None
    a3OverA2 = TK.tk_mul(P, Kv, D, a3, invA2)
    one = TK.tk_cst(P, False, 1)
    a34SubMu32 = TK.tk_sub(tk_pow4(Kv, D, A3), tk_sq(Kv, D, mu3))
    for x in (a2, a3, A2, A3, TK.tk_sub(one, A2), TK.tk_sub(one, A3), TK.tk_sub(A2, A3), mu2, mu3, a34SubMu32):
        if not cb_nz(TK.tk_toCB(P, D, x)):
            return None
    return dict(sg3=sg3, a2=a2, a3=a3, A2=A2, A3=A3, w1=w1, w2=w2, w3=w3, mu2=mu2, mu3=mu3, a3OverA2=a3OverA2)

def build_base_uv(u0_f, v0_f, h_f, sg3):
    u0 = ptr(u0_f); v0 = ptr(v0_f)
    dx = fx(h_f); dy = fx(h_f); D = (dx, dy, [])
    u = TK.tk_add(TK.tk_ofPt(u0), tk_varX())
    v = TK.tk_add(TK.tk_ofPt(v0), tk_varY())
    a2 = TK.tk_add(u, TK.tk_mul(P, K, D, tk_I(), v))
    R2 = TK.tk_add(tk_sq(K, D, u), tk_sq(K, D, v))
    one = TK.tk_cst(P, False, 1)
    N1 = TK.tk_sub(tk_sq(K, D, R2), u)
    N2 = TK.tk_mul(P, K, D, R2, TK.tk_sub(one, TK.tk_mul(P, K, D, u, R2)))
    Qf = TK.tk_add(TK.tk_sub(one, TK.tk_mul(P, K, D, TK.tk_cst(P, False, 2), TK.tk_mul(P, K, D, u, R2))), tk_cube(K, D, R2))
    su = TK.tk_neg(u) if not sg3 else u
    Prhs = TK.tk_mul(P, K, D, TK.tk_mul(P, K, D, su, tk_sq(K, D, v)), tk_sq(K, D, Qf))
    bn = base_uv_num(mp.mpf(u0_f), mp.mpf(v0_f), sg3)
    cbrtCand = make_cbrt_cand(K, Prhs, bn['N3'], real_only=True)
    N3 = cert_cbrt(K, D, Prhs, cbrtCand)
    assert N3 is not None, "base N3 cert_cbrt failed"
    bc = dict(
        cbrtCand=cbrtCand,
        invSum=make_inv_cand(K, D, TK.tk_add(TK.tk_add(N1, N2), N3)),
        invN1=make_inv_cand(K, D, N1),
        invN3=make_inv_cand(K, D, N3),
        invDenA3=make_inv_cand(K, D, TK.tk_add(TK.tk_mul(P, K, D, N1, a2), N2)),
        invA2=make_inv_cand(K, D, a2),
    )
    bm = finish_base_models(K, D, sg3, a2, N1, N2, N3, bc)
    assert bm is not None, "finishBaseModels UV failed"
    return u0, v0, dx, dy, D, bc, bm

def build_base_tv(t0_f, v0_f, h_f, sg3):
    t0 = ptr(t0_f); v0 = ptr(v0_f)
    dx = fx(h_f); dy = fx(h_f); D = (dx, dy, [])
    t = TK.tk_add(TK.tk_ofPt(t0), tk_varX())
    v = TK.tk_add(TK.tk_ofPt(v0), tk_varY())
    assert cb_rePos(TK.tk_toCB(P, D, t))
    t3 = tk_cube(K, D, t)
    u = TK.tk_neg(t3) if not sg3 else t3
    a2 = TK.tk_add(u, TK.tk_mul(P, K, D, tk_I(), v))
    R2 = TK.tk_add(tk_sq(K, D, u), tk_sq(K, D, v))
    one = TK.tk_cst(P, False, 1)
    N1 = TK.tk_sub(tk_sq(K, D, R2), u)
    N2 = TK.tk_mul(P, K, D, R2, TK.tk_sub(one, TK.tk_mul(P, K, D, u, R2)))
    Qf = TK.tk_add(TK.tk_sub(one, TK.tk_mul(P, K, D, TK.tk_cst(P, False, 2), TK.tk_mul(P, K, D, u, R2))), tk_cube(K, D, R2))
    v2Q2 = TK.tk_mul(P, K, D, tk_sq(K, D, v), tk_sq(K, D, Qf))
    bn = base_tv_num(mp.mpf(t0_f), mp.mpf(v0_f), sg3)
    cbrtCand = make_cbrt_cand(K, v2Q2, bn['cVQ'], real_only=True)
    cVQ = cert_cbrt(K, D, v2Q2, cbrtCand)
    assert cVQ is not None and cb_rePos(TK.tk_toCB(P, D, cVQ)), "base TV cVQ cert_cbrt failed"
    N3 = TK.tk_mul(P, K, D, t, cVQ)
    bc = dict(
        cbrtCand=cbrtCand,
        invSum=make_inv_cand(K, D, TK.tk_add(TK.tk_add(N1, N2), N3)),
        invN1=make_inv_cand(K, D, N1),
        invN3=make_inv_cand(K, D, N3),
        invDenA3=make_inv_cand(K, D, TK.tk_add(TK.tk_mul(P, K, D, N1, a2), N2)),
        invA2=make_inv_cand(K, D, a2),
    )
    bm = finish_base_models(K, D, sg3, a2, N1, N2, N3, bc)
    assert bm is not None, "finishBaseModels TV failed"
    return t0, v0, dx, dy, D, bc, bm

def drop_base(D, bm):
    return dict(
        sg3=bm['sg3'],
        **{k: drop_order(Kd, D, bm[k]) for k in ('a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3', 'mu2', 'mu3', 'a3OverA2')}
    )

def eval_rhoS(Kv, D, bm, s):
    return TK.tk_neg(TK.tk_add(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, bm['mu2'], bm['A2']), tk_cube(Kv, D, s)),
                               TK.tk_mul(P, Kv, D, bm['mu3'], bm['A3'])))

def eval_T12(Kv, D, bm, s, v):
    return TK.tk_mul(P, Kv, D, TK.tk_sub(TK.tk_cst(P, False, 1), bm['A2']),
                     TK.tk_sub(TK.tk_mul(P, Kv, D, bm['A2'], tk_sq(Kv, D, s)), tk_sq(Kv, D, v)))

def eval_T13(Kv, D, bm, v):
    raw = TK.tk_mul(P, Kv, D, TK.tk_sub(TK.tk_cst(P, False, 1), bm['A3']), TK.tk_sub(bm['A3'], tk_sq(Kv, D, v)))
    return TK.tk_neg(raw) if bm['sg3'] else raw

def eval_T23(Kv, D, bm, s):
    raw = TK.tk_mul(P, Kv, D, TK.tk_sub(bm['A2'], bm['A3']),
                    TK.tk_sub(bm['A3'], TK.tk_mul(P, Kv, D, bm['A2'], tk_sq(Kv, D, s))))
    return TK.tk_neg(raw) if bm['sg3'] else raw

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

def eval_EwSlope(Kv, D, bm, s, v, u12, u13, u23):
    c1 = TK.tk_cst(P, False, 1); c2 = TK.tk_cst(P, False, 2); c3 = TK.tk_cst(P, False, 3)
    s2 = tk_sq(Kv, D, s); s3 = TK.tk_mul(P, Kv, D, s, s2)
    v2 = tk_sq(Kv, D, v); v3 = TK.tk_mul(P, Kv, D, v, v2)
    a2_3 = tk_cube(Kv, D, bm['a2']); a2_4 = TK.tk_mul(P, Kv, D, bm['a2'], a2_3)
    a3_3 = tk_cube(Kv, D, bm['a3']); a3_4 = TK.tk_mul(P, Kv, D, bm['a3'], a3_3)
    u12_2 = tk_sq(Kv, D, u12); u13_2 = tk_sq(Kv, D, u13); u23_2 = tk_sq(Kv, D, u23)
    u12_3 = TK.tk_mul(P, Kv, D, u12, u12_2); u13_3 = TK.tk_mul(P, Kv, D, u13, u13_2); u23_3 = TK.tk_mul(P, Kv, D, u23, u23_2)
    inv3v2 = TK.tk_inv(P, Kv, D, TK.tk_mul(P, Kv, D, c3, v2))
    if inv3v2 is None: return None
    qv3 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c3, TK.tk_mul(P, Kv, D, bm['mu2'], bm['A2'])), s2))
    qv = TK.tk_mul(P, Kv, D, qv3, inv3v2)
    qT12 = TK.tk_mul(P, Kv, D, TK.tk_sub(c1, bm['A2']),
                     TK.tk_sub(TK.tk_mul(P, Kv, D, bm['A2'], TK.tk_mul(P, Kv, D, c2, s)),
                               TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c2, v), qv)))
    qT13_r = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_sub(c1, bm['A3']), TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c2, v), qv)))
    qT13 = TK.tk_neg(qT13_r) if bm['sg3'] else qT13_r
    qT23_r = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, TK.tk_sub(bm['A2'], bm['A3']), bm['A2']), TK.tk_mul(P, Kv, D, c2, s)))
    qT23 = TK.tk_neg(qT23_r) if bm['sg3'] else qT23_r
    inv2u12 = TK.tk_inv(P, Kv, D, TK.tk_mul(P, Kv, D, c2, u12))
    inv2u13 = TK.tk_inv(P, Kv, D, TK.tk_mul(P, Kv, D, c2, u13))
    inv2u23 = TK.tk_inv(P, Kv, D, TK.tk_mul(P, Kv, D, c2, u23))
    if inv2u12 is None or inv2u13 is None or inv2u23 is None: return None
    qu12 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, tk_sq(Kv, D, u12_2), inv2u12), qT12))
    qu13 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, tk_sq(Kv, D, u13_2), inv2u13), qT13))
    qu23 = TK.tk_neg(TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, tk_sq(Kv, D, u23_2), inv2u23), qT23))
    qs2 = TK.tk_mul(P, Kv, D, c2, s); qs3 = TK.tk_mul(P, Kv, D, c3, s2)
    qv2 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c2, v), qv)
    qu12_3 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c3, u12_2), qu12)
    qu13_3 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c3, u13_2), qu13)
    qu23_3 = TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, c3, u23_2), qu23)
    P1 = TK.tk_sub(TK.tk_mul(P, Kv, D, v3, u12_3), TK.tk_mul(P, Kv, D, a3_3, u23_3))
    qP1 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, D, qv3, u12_3), TK.tk_mul(P, Kv, D, v3, qu12_3)),
                    TK.tk_mul(P, Kv, D, a3_3, qu23_3))
    Q1 = TK.tk_sub(TK.tk_mul(P, Kv, D, a2_4, s2), v2)
    qQ1 = TK.tk_sub(TK.tk_mul(P, Kv, D, a2_4, qs2), qv2)
    P1Q1 = TK.tk_mul(P, Kv, D, P1, Q1)
    qP1Q1 = TK.tk_add(TK.tk_mul(P, Kv, D, qP1, Q1), TK.tk_mul(P, Kv, D, P1, qQ1))
    qT1 = TK.tk_mul(P, Kv, D, bm['a3'], TK.tk_add(P1Q1, TK.tk_mul(P, Kv, D, s, qP1Q1)))
    P2 = TK.tk_sub(TK.tk_mul(P, Kv, D, v3, u13_3), TK.tk_mul(P, Kv, D, TK.tk_mul(P, Kv, D, s3, a2_3), u23_3))
    qP2 = TK.tk_sub(TK.tk_add(TK.tk_mul(P, Kv, D, qv3, u13_3), TK.tk_mul(P, Kv, D, v3, qu13_3)),
                    TK.tk_mul(P, Kv, D, a2_3, TK.tk_add(TK.tk_mul(P, Kv, D, qs3, u23_3), TK.tk_mul(P, Kv, D, s3, qu23_3))))
    Q2 = TK.tk_sub(a3_4, v2); qQ2 = TK.tk_neg(qv2)
    qT2 = TK.tk_mul(P, Kv, D, bm['a2'], TK.tk_add(TK.tk_mul(P, Kv, D, qP2, Q2), TK.tk_mul(P, Kv, D, P2, qQ2)))
    return TK.tk_sub(qT1, qT2)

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

def eval_num(s, v, mu2, mu3, a2, a3, A2, A3, sg3, u12r, u13r, u23r):
    sg3s = -1 if sg3 else 1
    T12 = (1 - A2) * (A2 * s * s - v * v)
    T13 = sg3s * (1 - A3) * (A3 - v * v)
    T23 = sg3s * (A2 - A3) * (A3 - A2 * s * s)
    pick = lambda T, ref: (lambda r: r if abs(r - ref) <= abs(-r - ref) else -r)(1 / mp.sqrt(T))
    u12 = pick(T12, u12r); u13 = pick(T13, u13r); u23 = pick(T23, u23r)
    v2 = v * v; v3 = v2 * v; s2 = s * s; s3 = s2 * s
    a2_3 = a2 ** 3; a3_3 = a3 ** 3; a2_4 = a2_3 * a2; a3_4 = a3_3 * a3
    f1 = v3 * u12 ** 3 - a3_3 * u23 ** 3
    f2 = v3 * u13 ** 3 - s3 * a2_3 * u23 ** 3
    P1 = a2_4 * s2 - v2; P2 = a3_4 - v2
    Ew = a3 * s * f1 * P1 - a2 * f2 * P2
    dv = -mu2 * A2 * s2 / v2; dv2 = 2 * v * dv; dv3 = 3 * v2 * dv
    du12 = -mp.mpf('0.5') * u12 ** 3 * (1 - A2) * (2 * A2 * s - dv2)
    du13 = -mp.mpf('0.5') * u13 ** 3 * sg3s * (1 - A3) * (-dv2)
    du23 = -mp.mpf('0.5') * u23 ** 3 * sg3s * (A2 - A3) * (-2 * A2 * s)
    df1 = dv3 * u12 ** 3 + 3 * v3 * u12 ** 2 * du12 - 3 * a3_3 * u23 ** 2 * du23
    df2 = dv3 * u13 ** 3 + 3 * v3 * u13 ** 2 * du13 - 3 * s2 * a2_3 * u23 ** 3 - 3 * s3 * a2_3 * u23 ** 2 * du23
    dEw = a3 * (f1 * P1 + s * df1 * P1 + s * f1 * (2 * a2_4 * s - dv2)) - a2 * (df2 * P2 + f2 * (-dv2))
    return Ew, dEw, u12, u13, u23

def pp_main_homog_val(a2, a3, mu2, mu3, s, v):
    s2 = s * s; v2 = v * v
    k1s = (a2 ** 2 * s2 - v2) ** 3 * (a3 ** 6 * mu3 ** 2 * (1 - a2 ** 2) ** 3)
    k2s = (a3 ** 2 - v2) ** 3 * (a2 ** 6 * mu2 ** 2 * (1 - a3 ** 2))
    k3s = (a3 ** 2 - a2 ** 2 * s2) ** 3 * (a2 ** 2 - a3 ** 2)
    E1s = ((1 - a3 ** 2) * mu2) * (a3 ** 4 - a2 ** 4 * s2)
    E2s = ((-(1 - a3 ** 2) * mu2 * a2 ** 4) * v2 +
           (a3 ** 2 * a2 ** 2 * (1 + mu2 + mu3)) * (v2 - a3 ** 4)) - \
          (a3 ** 2 * (1 - a3 ** 2) * a2 ** 2) * (a3 ** 2 + mu3 * v2)
    E3s = (mu2 * mu3 * a3 ** 2 * (a2 ** 2 - a3 ** 2) * (a3 ** 2 - 1)) * (a2 ** 4 * s2 - v2)
    Tb = (k1s * k3s) * ((mu2 * a2 ** 2) ** 2 * (E2s * E2s))
    Ta = (k1s * k2s) * (E1s * E1s)
    Tc = a3 ** 4 * ((k2s * k3s) * (E3s * E3s))
    return (v2 * v2) * (Tb * Tb) - (2 * (s2 * v2)) * (Tb * (Ta + v2 * Tc)) + (s2 * s2) * ((Ta - v2 * Tc) ** 2)

def find_all_roots_at_center(bn):
    assert not bn['sg3'], "PP helper expects sg3=False"
    with mp.workdps(240):
        bn_hp = base_uv_num(mp.mpf(bn['u']), mp.mpf(bn['v']), False)
        mu2, mu3, a2, a3, A2, A3 = bn_hp['mu2'], bn_hp['mu3'], bn_hp['a2'], bn_hp['a3'], bn_hp['A2'], bn_hp['A3']
        w1 = mp.exp(2j * mp.pi / 3)
        Nfft = 128
        R = mp.mpf('1.0')
        vals = []
        pts = []
        for k in range(Nfft):
            sk = R * mp.exp(2j * mp.pi * k / Nfft)
            pts.append(sk)
            rho = -(mu2 * A2 * sk ** 3 + mu3 * A3)
            v0 = mp.cbrt(rho)
            nv = (pp_main_homog_val(a2, a3, mu2, mu3, sk, v0) *
                  pp_main_homog_val(a2, a3, mu2, mu3, sk, w1 * v0) *
                  pp_main_homog_val(a2, a3, mu2, mu3, sk, w1 * w1 * v0))
            vals.append(nv)

        coeffs = []
        for j in range(121):
            acc = mp.mpc(0)
            for k in range(Nfft):
                acc += vals[k] * (pts[k] ** (-j))
            coeffs.append(acc / Nfft)

        p_desc = list(reversed(coeffs))

        r0 = a3 / a2
        for step in range(12):
            q = [p_desc[0]]
            for c in p_desc[1:]:
                q.append(c + q[-1] * r0)
            rem = q.pop()
            assert abs(rem) < mp.mpf('1e-100') * max(abs(x) for x in p_desc), f"PP12 div step {step} rem={abs(rem)}"
            p_desc = q
        assert len(p_desc) == 109
        raw_roots = mp.polyroots(p_desc, maxsteps=500, extraprec=80)

    out = []
    for sr in raw_roots:
        s = mp.mpc(sr)
        rho = -(bn['mu2'] * bn['A2'] * s ** 3 + bn['mu3'] * bn['A3'])
        vbase = mp.cbrt(rho)
        best = None
        for m in range(3):
            vm = vbase * (W1C ** m)
            T12 = (1 - bn['A2']) * (bn['A2'] * s * s - vm * vm)
            T13 = (1 - bn['A3']) * (bn['A3'] - vm * vm)
            T23 = (bn['A2'] - bn['A3']) * (bn['A3'] - bn['A2'] * s * s)
            r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
            for e12 in (1, -1):
                for e13 in (1, -1):
                    ew, dew, u12, u13, u23 = eval_num(s, vm, bn['mu2'], bn['mu3'], bn['a2'], bn['a3'],
                                                      bn['A2'], bn['A3'], False, e12 * r12, e13 * r13, r23)
                    cand = (abs(ew), s, vm, u12, u13, u23)
                    if best is None or cand[0] < best[0]:
                        best = cand
        _, s, v, u12, u13, u23 = best
        for _ in range(15):
            u_ = mp.cbrt(-(bn['mu2'] * bn['A2'] * s ** 3 + bn['mu3'] * bn['A3']))
            v = min([u_ * W1C ** k for k in range(3)], key=lambda z: abs(z - v))
            ew, dew, u12, u13, u23 = eval_num(s, v, bn['mu2'], bn['mu3'], bn['a2'], bn['a3'],
                                              bn['A2'], bn['A3'], False, u12, u13, u23)
            s -= ew / dew
            if abs(ew / dew) < 1e-60:
                break
        assert abs(ew) < 1e-50, f"root failed EwClean refine: {abs(ew)}"
        out.append((s, v, u12, u13, u23))
    return out

def fmt_pt(a):
    return f"(Pt.mk {a[0]} {a[1]} {a[2]} {a[3]})"

def fmt_tk(f):
    co_s = "[" + ", ".join("[" + ", ".join(fmt_pt(a) for a in row) + "]" for row in f[0]) + "]"
    ls_s = "[" + ", ".join(fmt_pt(a) for a in f[1]) + "]"
    return f"(TK.mk {co_s} {ls_s} {f[2]})"

def fmt_mat5(Q):
    return "[" + ", ".join("[" + ", ".join(fmt_tk(Q[i][j]) for j in range(5)) + "]" for i in range(5)) + "]"

def fmt_signkill(sk):
    if sk[0] == 'k3_j5df':
        return f"(SignKill.k3_j5df {fmt_mat5(sk[1])})"
    return f"SignKill.{sk[0]}"

def fmt_basecert(bc):
    return (f"(BaseCert.mk {fmt_tk(bc['cbrtCand'])} {fmt_tk(bc['invSum'])} {fmt_tk(bc['invN1'])} "
            f"{fmt_tk(bc['invN3'])} {fmt_tk(bc['invDenA3'])} {fmt_tk(bc['invA2'])})")

def fmt_degen9(dc):
    p12 = "[" + ", ".join(fmt_tk(x) for x in dc['p12']) + "]"
    p13 = "[" + ", ".join(fmt_tk(x) for x in dc['p13']) + "]"
    p23 = "[" + ", ".join(fmt_tk(x) for x in dc['p23']) + "]"
    return f"(Degen9Cert.mk {p12} {p13} {p23})"

def fmt_classcert(cc):
    oc = cc['other11']
    oc_s = f"(Other11Cert.mk {fmt_tk(oc['u12_m1'])} {fmt_tk(oc['u13_m1'])} {fmt_tk(oc['u12_m2'])} {fmt_tk(oc['u13_m2'])})"
    return (f"(ClassCert.mk {fmt_tk(cc['sC'])} {cc['radS']} {fmt_tk(cc['aInv'])} "
            f"{fmt_tk(cc['vCand'])} {fmt_tk(cc['u12Cand'])} {fmt_tk(cc['u13Cand'])} {fmt_tk(cc['u23Cand'])} "
            f"{oc_s} {fmt_signkill(cc['killPos'])} {fmt_signkill(cc['killNeg'])})")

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

def build_class_cert(D, bm, bmD, GB, h, root_tuple, allow_k3=True):
    s0, v0, u12_0, u13_0, u23_0 = root_tuple

    per = [None] * len(GRID)
    per[0] = (s0, v0, u12_0, u13_0, u23_0)
    for gi in range(1, len(GRID)):
        gu, gv = GRID[gi]
        jn = min(range(gi), key=lambda j: (GRID[j][0] - gu) ** 2 + (GRID[j][1] - gv) ** 2)
        sc, vc, u12c, u13c, u23c = per[jn]
        bg = GB[gi]
        for _ in range(25):
            u_ = mp.cbrt(-(bg['mu2'] * bg['A2'] * sc ** 3 + bg['mu3'] * bg['A3']))
            vc = min([u_ * W1C ** k for k in range(3)], key=lambda z: abs(z - vc))
            Ew, dEw, u12c, u13c, u23c = eval_num(sc, vc, bg['mu2'], bg['mu3'], bg['a2'], bg['a3'], bg['A2'], bg['A3'], bg['sg3'], u12c, u13c, u23c)
            sc -= Ew / dEw
            if abs(Ew / dEw) < 1e-50:
                break
        per[gi] = (sc, vc, u12c, u13c, u23c)
    sC = fit_tk([q[0] for q in per], h)

    rhoC = eval_rhoS(K, D, bm, sC)
    vCand = make_cbrt_cand(K, rhoC, v0)
    vC = cert_cbrt(K, D, rhoC, vCand)
    if vC is None: return None, "vC"
    u12Cand = make_rsqrt_cand(K, eval_T12(K, D, bm, sC, vC), u12_0)
    u13Cand = make_rsqrt_cand(K, eval_T13(K, D, bm, vC), u13_0)
    u23Cand = make_rsqrt_cand(K, eval_T23(K, D, bm, sC), u23_0)
    u12C = cert_rsqrt(K, D, eval_T12(K, D, bm, sC, vC), u12Cand)
    u13C = cert_rsqrt(K, D, eval_T13(K, D, bm, vC), u13Cand)
    u23C = cert_rsqrt(K, D, eval_T23(K, D, bm, sC), u23Cand)
    if None in (u12C, u13C, u23C): return None, "uC"
    ewC = eval_EwClean(K, D, bm, sC, vC, u12C, u13C, u23C)

    dEw_c = eval_EwSlope(K, D, bm, sC, vC, u12C, u13C, u23C)
    if dEw_c is None: return None, "dEw_c"
    aInv = make_inv_cand(K, D, dEw_c)
    aEw = cb_up(TK.tk_toCB(P, D, TK.tk_mul(P, K, D, aInv, ewC)))
    aD = drop_order(Kd, D, aInv)

    chosen = None
    for mult in (2, 4, 8, 20, 60):
        radS = max(aEw * mult + 100, fx(mp.mpf('1e-14')))
        sBox = (sC[0], [], radS)
        vB = cert_cbrt(K, D, eval_rhoS(K, D, bm, sBox), vCand)
        if vB is None: continue
        u12B = cert_rsqrt(K, D, eval_T12(K, D, bm, sBox, vB), u12Cand)
        u13B = cert_rsqrt(K, D, eval_T13(K, D, bm, vB), u13Cand)
        u23B = cert_rsqrt(K, D, eval_T23(K, D, bm, sBox), u23Cand)
        if None in (u12B, u13B, u23B): continue
        sD = drop_order(Kd, D, sBox); vD = drop_order(Kd, D, vB)
        u12D = drop_order(Kd, D, u12B); u13D = drop_order(Kd, D, u13B); u23D = drop_order(Kd, D, u23B)
        dEwB = eval_EwSlope(Kd, D, bmD, sD, vD, u12D, u13D, u23D)
        if dEwB is None: continue
        kLip = cb_up(TK.tk_toCB(P, D, TK.tk_sub(TK.tk_cst(P, False, 1), TK.tk_mul(P, Kd, D, aD, dEwB))))
        if kLip < ONE and aEw + cdivP(P, kLip * radS) <= radS:
            chosen = (radS, sBox, vB, u12B, u13B, u23B, sD, vD, u12D, u13D, u23D)
            break
    if chosen is None: return None, "kraw"
    radS, sBox, vB, u12B, u13B, u23B, sD, vD, u12D, u13D, u23D = chosen

    n3B = eval_N3h(K, D, bm, sBox, vB)
    n5B = eval_N5h(K, D, bm, sBox, vB, u12B, u13B, u23B)
    dNB = eval_DeltaNh(K, D, bm, sBox, vB)
    z1B = eval_Z1nh(K, D, bm, sBox, vB, u12B, u13B, u23B)
    for x in (sBox, vB, dNB, TK.tk_sub(tk_cube(K, D, sBox), tk_cube(K, D, vB)), n5B, z1B):
        if not cb_nz(TK.tk_toCB(P, D, x)):
            return None, "nd"

    omgT, omg2T = tk_omg(), tk_omg2()
    for (a, b) in ((u12D, TK.tk_neg(u13D)), (TK.tk_neg(u12D), u13D), (TK.tk_neg(u12D), TK.tk_neg(u13D))):
        if not cb_nz(TK.tk_toCB(P, D, eval_EwClean(Kd, D, bmD, sD, vD, a, b, u23D))):
            return None, "o11_m0"
    b0 = GB[0]; sg3s = -1 if bm['sg3'] else 1
    oc = {}
    for m_idx, (omT, omC) in ((1, (omgT, W1C)), (2, (omg2T, W1C ** 2))):
        vm = TK.tk_mul(P, Kd, D, omT, vD)
        vm_n = omC * v0
        T12m = eval_T12(Kd, D, bmD, sD, vm); T13m = eval_T13(Kd, D, bmD, vm)
        c12m = make_rsqrt_cand(Kd, T12m, 1 / mp.sqrt((1 - b0['A2']) * (b0['A2'] * s0 ** 2 - vm_n ** 2)))
        c13m = make_rsqrt_cand(Kd, T13m, 1 / mp.sqrt(sg3s * (1 - b0['A3']) * (b0['A3'] - vm_n ** 2)))
        r12m = cert_rsqrt(Kd, D, T12m, c12m); r13m = cert_rsqrt(Kd, D, T13m, c13m)
        if r12m is None or r13m is None: return None, f"o11_rsqrt_m{m_idx}"
        for a in (r12m, TK.tk_neg(r12m)):
            for b in (r13m, TK.tk_neg(r13m)):
                if not cb_nz(TK.tk_toCB(P, D, eval_EwClean(Kd, D, bmD, sD, vm, a, b, u23D))):
                    return None, f"o11_nz_m{m_idx}"
        oc[f'u12_m{m_idx}'] = c12m; oc[f'u13_m{m_idx}'] = c13m

    n5n3c = TK.tk_mul(P, K, D, n5B, tk_conj(n3B))
    if cb_imNz(TK.tk_toCB(P, D, n5n3c)):
        kp, kn = ('imNzN5N3',), ('imNzN5N3',)
    else:
        def pick_sign_kill(u12s, u13s, u23s, n53s):
            if cb_reNeg(TK.tk_toCB(P, D, n53s)):
                return ('reNegN5N3',)
            if cb_notNonnegReal(TK.tk_toCB(P, D, eval_E3dDF(K, D, bm, sBox, vB, u12s, u13s, u23s))):
                return ('k2_e3d',)
            if cb_reNeg(TK.tk_toCB(P, D, eval_PolyHolderDF(K, D, bm, sBox, vB, u12s, u13s, u23s))):
                return ('k4_holder',)
            if allow_k3:
                Q_tk, nrm = make_poly_Q_and_check_K3(K, D, bm, sBox, vB, u12s, u13s, u23s)
                if Q_tk is not None:
                    return ('k3_j5df', Q_tk)
            return None
        kp = pick_sign_kill(u12B, u13B, u23B, n5n3c)
        kn = pick_sign_kill(TK.tk_neg(u12B), TK.tk_neg(u13B), TK.tk_neg(u23B), TK.tk_neg(n5n3c))
        if kp is None or kn is None:
            return None, f"kill({kp},{kn})"
    return dict(sC=sC, radS=radS, aInv=aInv, vCand=vCand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand,
                other11=oc, killPos=kp, killNeg=kn), "ok"

def main():
    global Kd
    t_start = time.time()
    print(f"=== Generating C41PfaffCanary_v1 (P={P}, K={K}, Kd={Kd}) ===", flush=True)

    A2_w = mp.mpc('-0.21329642600117928949', '10.770413590158558182')
    A3_w = mp.conj(A2_w)
    P15_w = mp.mpf('-0.69539592158856916768')
    P25_w = mp.mpc('0.17174557254211384367', '-0.081807608456174393742')
    P35_w = mp.conj(P25_w)
    a2_s = mp.sqrt(A3_w / A2_w)
    if mp.re(a2_s) > 0:
        a2_s = -a2_s
    t_w = mp.cbrt(-mp.re(a2_s))
    v_w = mp.im(a2_s)

    t_c = mp.mpf(int(mp.nint(t_w * (1 << 20)))) / (1 << 20)
    v_c = mp.mpf(int(mp.nint(v_w * (1 << 20)))) / (1 << 20)
    h_w = mp.mpf(2) ** (-7)
    assert abs(t_w - t_c) < h_w / 1000 and abs(v_w - v_c) < h_w / 1000
    t0_w, v0_w, dx_w, dy_w, D_w, bc_w, bm_w = build_base_tv(t_c, v_c, h_w, False)
    bn_w = base_tv_num(t_c, v_c, False)

    bn_exact = base_tv_num(t_w, v_w, False)
    x0_w = P35_w / P25_w; y0_w = P15_w / P25_w
    s0 = x0_w / y0_w; v0 = 1 / y0_w
    T12 = (1 - bn_exact['A2']) * (bn_exact['A2'] * s0 ** 2 - v0 ** 2)
    T13 = (1 - bn_exact['A3']) * (bn_exact['A3'] - v0 ** 2)
    T23 = (bn_exact['A2'] - bn_exact['A3']) * (bn_exact['A3'] - bn_exact['A2'] * s0 ** 2)
    r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
    _, u12_0, u13_0, u23_0 = min(
        ((abs(eval_num(s0, v0, bn_exact['mu2'], bn_exact['mu3'], bn_exact['a2'], bn_exact['a3'],
                       bn_exact['A2'], bn_exact['A3'], False, r12, e13 * r13, e23 * r23)[0]),
          r12, e13 * r13, e23 * r23) for e13 in (1, -1) for e23 in (1, -1)),
        key=lambda t: t[0])

    for _ in range(20):
        u_ = mp.cbrt(-(bn_w['mu2'] * bn_w['A2'] * s0 ** 3 + bn_w['mu3'] * bn_w['A3']))
        v0 = min([u_ * W1C ** k for k in range(3)], key=lambda z: abs(z - v0))
        Ew, dEw, u12_0, u13_0, u23_0 = eval_num(s0, v0, bn_w['mu2'], bn_w['mu3'], bn_w['a2'], bn_w['a3'],
                                                bn_w['A2'], bn_w['A3'], False, u12_0, u13_0, u23_0)
        s0 -= Ew / dEw

    N3_w = -bn_w['A2'] * (v0 ** 3 - s0 ** 3)
    q12h = v0 ** 3 * bn_w['a2'] ** 3 * s0 ** 3 * u12_0 ** 3
    q13h = v0 ** 3 * bn_w['a3'] ** 3 * u13_0 ** 3
    q23h = bn_w['a2'] ** 3 * bn_w['a3'] ** 3 * s0 ** 3 * u23_0 ** 3
    N5_w = bn_w['A2'] * bn_w['A3'] * (q12h - q13h) + bn_w['A2'] * (q13h - q23h) + bn_w['A3'] * (q23h - q12h)
    if mp.re(N5_w * mp.conj(N3_w)) < 0:
        u12_0, u13_0, u23_0 = -u12_0, -u13_0, -u23_0
    GB_w = [base_tv_num(t_c + gu * h_w, v_c + gv * h_w, False) for gu, gv in GRID]
    per_w = [None] * len(GRID); per_w[0] = (s0, v0, u12_0, u13_0, u23_0)
    for gi in range(1, len(GRID)):
        gu, gv = GRID[gi]
        jn = min(range(gi), key=lambda j: (GRID[j][0] - gu) ** 2 + (GRID[j][1] - gv) ** 2)
        sc, vc, u12c, u13c, u23c = per_w[jn]; bg = GB_w[gi]
        for _ in range(25):
            u_ = mp.cbrt(-(bg['mu2'] * bg['A2'] * sc ** 3 + bg['mu3'] * bg['A3']))
            vc = min([u_ * W1C ** k for k in range(3)], key=lambda z: abs(z - vc))
            Ew, dEw, u12c, u13c, u23c = eval_num(sc, vc, bg['mu2'], bg['mu3'], bg['a2'], bg['a3'],
                                                 bg['A2'], bg['A3'], False, u12c, u13c, u23c)
            sc -= Ew / dEw
            if abs(Ew / dEw) < 1e-50: break
        per_w[gi] = (sc, vc, u12c, u13c, u23c)
    sC_w = fit_tk([q[0] for q in per_w], h_w)
    radS_w = fx(mp.mpf(10) ** (-8))
    sBox_w = (sC_w[0], [], radS_w)
    vCand_w = make_cbrt_cand(K, eval_rhoS(K, D_w, bm_w, sC_w), v0)
    vB_w = cert_cbrt(K, D_w, eval_rhoS(K, D_w, bm_w, sBox_w), vCand_w)
    assert vB_w is not None
    u12Cand_w = make_rsqrt_cand(K, eval_T12(K, D_w, bm_w, sBox_w, vB_w), u12_0)
    u13Cand_w = make_rsqrt_cand(K, eval_T13(K, D_w, bm_w, vB_w), u13_0)
    u23Cand_w = make_rsqrt_cand(K, eval_T23(K, D_w, bm_w, sBox_w), u23_0)
    u12B_w = cert_rsqrt(K, D_w, eval_T12(K, D_w, bm_w, sBox_w, vB_w), u12Cand_w)
    u13B_w = cert_rsqrt(K, D_w, eval_T13(K, D_w, bm_w, vB_w), u13Cand_w)
    u23B_w = cert_rsqrt(K, D_w, eval_T23(K, D_w, bm_w, sBox_w), u23Cand_w)
    assert None not in (u12B_w, u13B_w, u23B_w)
    Q_w, nrm_w = make_poly_Q_and_check_K3(K, D_w, bm_w, sBox_w, vB_w, u12B_w, u13B_w, u23B_w)
    assert Q_w is not None, f"Witness K3 failed: norm={nrm_w}"
    print(f"CANARY A (H=1.0205 PP witness smooth (t,v) h=2^-7): K3 PASS! ||I - Q*J5DF||_inf = {nrm_w:.6f}", flush=True)

    u_tile, v_tile = mp.mpf('-0.375'), mp.mpf('-0.875')
    bn_t = base_uv_num(u_tile, v_tile, False)
    print(f"Tile center (-0.375, -0.875): |a2|={float(abs(bn_t['a2'])):.4f}, |a3|={float(abs(bn_t['a3'])):.4f} (in D_+: {abs(bn_t['a3'])<=abs(bn_t['a2'])<=1})", flush=True)
    roots_t = find_all_roots_at_center(bn_t)
    print(f"Found {len(roots_t)} PP Pfaffian roots at tile center!", flush=True)
    assert len(roots_t) == 108, f"Expected 108 PP roots, got {len(roots_t)}"

    tile_ok = None
    for (kd_try, hexp) in ((2, 9), (3, 9), (4, 9)):
        Kd = kd_try
        h_t = mp.mpf(2) ** (-hexp)
        print(f"Testing FULL 108-class PP tile at Kd={Kd}, h = 2^-{hexp} (full width 2^-{hexp-1})...", flush=True)
        u0_t, v0_t, dx_t, dy_t, D_t, bc_t, bm_t = build_base_uv(u_tile, v_tile, h_t, False)
        bmD_t = drop_base(D_t, bm_t)
        if not check_degen4(D_t, bmD_t):
            continue
        dc_t = build_degen9(D_t, bmD_t, bn_t)
        if dc_t is None:
            continue
        GB_t = [base_uv_num(u_tile + gu * h_t, v_tile + gv * h_t, False) for gu, gv in GRID]
        classes = []
        fails = []
        stats = {}
        for idx, rt in enumerate(roots_t):
            cc, why = build_class_cert(D_t, bm_t, bmD_t, GB_t, h_t, rt, allow_k3=True)
            if cc is None:
                fails.append((idx, why))
            else:
                classes.append(cc)
                tag = cc['killPos'][0] if cc['killPos'][0] == 'imNzN5N3' else f"{cc['killPos'][0]}/{cc['killNeg'][0]}"
                stats[tag] = stats.get(tag, 0) + 1
        print(f"  Kd={Kd} h=2^-{hexp}: {len(classes)}/108 passed, {len(fails)} fails={fails[:5]}, verdicts={stats}", flush=True)
        if len(fails) == 0:
            ok_avoid = all(cb_nz(TK.tk_toCB(P, D_t, TK.tk_sub((c['sC'][0], [], c['radS']), bm_t['a3OverA2']))) for c in classes)
            ok_disj = True
            for i in range(len(classes)):
                for j in range(i + 1, len(classes)):
                    c1, c2 = classes[i], classes[j]
                    sep = distInf(TK.cen(c1['sC']), TK.cen(c2['sC'])) - TK.cbRad(P, D_t, TK.tk_sub(c1['sC'], c2['sC']))
                    if not (c1['radS'] + c2['radS'] < sep):
                        ok_disj = False; break
                if not ok_disj: break
            print(f"  Kd={Kd} h=2^-{hexp}: ok_avoid={ok_avoid}, ok_disj={ok_disj}", flush=True)
            if ok_avoid and ok_disj:
                tile_ok = (hexp, u0_t, v0_t, dx_t, dy_t, bc_t, dc_t, classes, stats)
                break
    assert tile_ok is not None, "No h passed all 108 classes!"
    hexp, u0_t, v0_t, dx_t, dy_t, bc_t, dc_t, classes, stats = tile_ok
    print(f"CANARY B (FULL 108-class PP tile h=2^-{hexp}): 108/108 CERTIFIED in {time.time()-t_start:.1f}s! stats={stats}", flush=True)

    base_dir = 'lean_src'
    chunks = [classes[i:i+6] for i in range(0, len(classes), 6)]
    assert len(chunks) == 18

    dlines = [
        "/-",
        "  C41PfaffCanaryData_v1.lean - Pure Core-Lean Certificate Data + Witness K3 + Tile Struct Check",
        f"  (NO Mathlib; P={P}, K={K}, Kd={Kd}; 100% 7-bit ASCII; default 200k/512; zero option overrides).",
        "-/",
        "",
        "import C41PfaffOps_v1",
        "",
        "namespace Smale6AllMasses.C41PfaffCanaryData",
        "",
        "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps",
        "",
        f"def canaryP : Nat := {P}",
        f"def canaryK : Nat := {K}",
        f"def canaryKd : Nat := {Kd}",
        "",
        "/-! ## Canary A Data: Exact 50-Digit `H = 1.0205` PP Witness in Smooth `(t, v)` (`h = 2^-7`) -/",
        f"def witT0 : Pt := {fmt_pt(t0_w)}",
        f"def witV0 : Pt := {fmt_pt(v0_w)}",
        f"def witDx : Nat := {dx_w}",
        f"def witDy : Nat := {dy_w}",
        f"def witBase : BaseCert := {fmt_basecert(bc_w)}",
        f"def witSC : TK := {fmt_tk(sC_w)}",
        f"def witRadS : Nat := {radS_w}",
        f"def witVCand : TK := {fmt_tk(vCand_w)}",
        f"def witU12Cand : TK := {fmt_tk(u12Cand_w)}",
        f"def witU13Cand : TK := {fmt_tk(u13Cand_w)}",
        f"def witU23Cand : TK := {fmt_tk(u23Cand_w)}",
    ]
    for ri in range(5):
        for cj in range(5):
            dlines.append(f"def witQ_{ri}_{cj} : TK := {fmt_tk(Q_w[ri][cj])}")
        dlines.append(f"def witQRow{ri} : List TK := [" + ", ".join(f"witQ_{ri}_{cj}" for cj in range(5)) + "]")
    dlines.append("def witPolyQ : List (List TK) := [witQRow0, witQRow1, witQRow2, witQRow3, witQRow4]")
    dlines.append("")
    dlines.append("theorem canary_witness_K3_chk :")
    dlines.append("    checkSingleClassK3 canaryP canaryK true false witT0 witV0 witDx witDy")
    dlines.append("      witBase witSC witRadS witVCand witU12Cand witU13Cand witU23Cand witPolyQ = true := by")
    dlines.append("  decide +kernel")
    dlines.append("")
    dlines.append(f"/-! ## Canary B Data: Full 108-Class PP Tile `(-3/8, -7/8)` in `D_+` (`h = 2^-{hexp}`) -/")
    dlines.append(f"def ppBase : BaseCert := {fmt_basecert(bc_t)}")
    dlines.append(f"def ppDegen9 : Degen9Cert := {fmt_degen9(dc_t)}")
    for idx, cc in enumerate(classes):
        def emit_sk(tag, sk):
            if sk[0] == 'k3_j5df':
                Qm = sk[1]
                for ri in range(5):
                    for cj in range(5):
                        dlines.append(f"def ppQ_{idx}_{tag}_{ri}_{cj} : TK := {fmt_tk(Qm[ri][cj])}")
                    dlines.append(f"def ppQRow_{idx}_{tag}_{ri} : List TK := [" + ", ".join(f"ppQ_{idx}_{tag}_{ri}_{cj}" for cj in range(5)) + "]")
                dlines.append(f"def ppQMat_{idx}_{tag} : List (List TK) := [ppQRow_{idx}_{tag}_0, ppQRow_{idx}_{tag}_1, ppQRow_{idx}_{tag}_2, ppQRow_{idx}_{tag}_3, ppQRow_{idx}_{tag}_4]")
                return f"(SignKill.k3_j5df ppQMat_{idx}_{tag})"
            return f"SignKill.{sk[0]}"
        kp_s = emit_sk("p", cc['killPos'])
        kn_s = emit_sk("n", cc['killNeg'])
        oc = cc['other11']
        dlines.append(f"def ppO11_{idx} : Other11Cert := Other11Cert.mk {fmt_tk(oc['u12_m1'])} {fmt_tk(oc['u13_m1'])} {fmt_tk(oc['u12_m2'])} {fmt_tk(oc['u13_m2'])}")
        dlines.append(f"def ppCls{idx} : ClassCert := ClassCert.mk {fmt_tk(cc['sC'])} {cc['radS']} {fmt_tk(cc['aInv'])} "
                      f"{fmt_tk(cc['vCand'])} {fmt_tk(cc['u12Cand'])} {fmt_tk(cc['u13Cand'])} {fmt_tk(cc['u23Cand'])} "
                      f"ppO11_{idx} {kp_s} {kn_s}")
    for ci in range(18):
        dlines.append(f"def ppChunk{ci} : List ClassCert := [" + ", ".join(f"ppCls{6*ci+j}" for j in range(6)) + "]")
    dlines.append("def ppClassesAll : List ClassCert := " + " ++ ".join(f"ppChunk{ci}" for ci in range(18)))
    dlines.append("def ppTileCert : TileCert :=")
    dlines.append(f"  TileCert.mk false {fmt_pt(u0_t)} {fmt_pt(v0_t)} {dx_t} {dy_t} {SQRT3_HALF} ppBase ppDegen9 ppClassesAll")
    dlines.append("")
    dlines.append("theorem canary_pp_struct_chk : checkTileStruct canaryP canaryK canaryKd false ppTileCert = true := by")
    dlines.append("  decide +kernel")
    dlines.append("")
    dlines.append("end Smale6AllMasses.C41PfaffCanaryData")
    dtext = "\n".join(dlines) + "\n"
    assert all(ord(c) < 128 for c in dtext)
    with open(f"{base_dir}/C41PfaffCanaryData_v1.lean", 'w') as f:
        f.write(dtext)
    print(f"Wrote C41PfaffCanaryData_v1.lean ({len(dtext)/1024:.1f} KiB, {len(dlines)} lines, 0 non-ASCII)", flush=True)

    for bi, (lo, hi) in enumerate(((0, 6), (6, 12), (12, 18)), start=1):
        clines = [
            f"/- C41PfaffCanaryChk{bi}_v1.lean - Pure Core-Lean `decide +kernel` Check for Classes {6*lo}..{6*hi-1} (NO Mathlib). -/",
            "",
            "import C41PfaffCanaryData_v1",
            "",
            f"namespace Smale6AllMasses.C41PfaffCanaryChk{bi}",
            "",
            "open Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffCanaryData",
            "",
        ]
        for ci in range(lo, hi):
            clines.append(f"theorem canary_pp_chunk{ci}_chk : checkTileClassSubset canaryP canaryK canaryKd false ppTileCert ppChunk{ci} = true := by")
            clines.append("  decide +kernel")
        clines.append("")
        clines.append(f"end Smale6AllMasses.C41PfaffCanaryChk{bi}")
        ctext = "\n".join(clines) + "\n"
        assert all(ord(c) < 128 for c in ctext)
        with open(f"{base_dir}/C41PfaffCanaryChk{bi}_v1.lean", 'w') as f:
            f.write(ctext)

    lines = [
        "/-",
        "  C41PfaffCanary_v1.lean - End-to-End `std3` Certified Canaries for the Cell 41 Pfaffian Route:",
        f"    1. Canary A: Exact 50-digit H=1.0205 PP witness K3 (`J7Inj`) in smooth `(t, v)` at `h = 2^-7` (||I-Q*J|| = {nrm_w:.6f}).",
        f"    2. Canary B: Full 108-class PP tile `(u0, v0) = (-3/8, -7/8)` inside `D_+` at `h = 2^-{hexp}` (all 5 verdicts live!).",
        "  100% pure 7-bit ASCII, default 200,000 heartbeats / 512 depth, zero option overrides, `std3` axioms.",
        "-/",
        "",
        "import C41PfaffSound_v1",
        "import C41PfaffCanaryData_v1",
        "import C41PfaffCanaryChk1_v1",
        "import C41PfaffCanaryChk2_v1",
        "import C41PfaffCanaryChk3_v1",
        "",
        "namespace Smale6AllMasses.C41PfaffCanary",
        "",
        "open Complex TTR41CX TTR41CX.T1 R147KTTR",
        "open Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffSound",
        "open Smale6AllMasses.C41PfaffCanaryData",
        "open Smale6AllMasses.C41PfaffCanaryChk1 Smale6AllMasses.C41PfaffCanaryChk2 Smale6AllMasses.C41PfaffCanaryChk3",
        "open Smale6AllMasses.Ttr41CplxCoreAndTransfer",
        "",
        "/-! ## Canary A: Exact 50-Digit `H = 1.0205` PP Witness `K3` (`J7Inj`) in Smooth `(t, v)` (`h = 2^-7`, `TTRHypNK`) -/",
        "theorem canary_witness_K3_j7Inj {p : TTRPt} (hm : TTRMass p) (hh : TTRHypNK p)",
        "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
        "    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv false * a3 ^ 2)",
        "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
        "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
        "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
        "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
        "      sgv false * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
        "    {tR : Real} (htR_pos : 0 < tR) (hu_eq : a2.re = if false then tR ^ 3 else -(tR ^ 3))",
        "    (hdx : |tR - (Pt.val canaryP witT0).re| <= (witDx : Real) / 2 ^ canaryP)",
        "    (hdy : |a2.im - (Pt.val canaryP witV0).re| <= (witDy : Real) / 2 ^ canaryP)",
        "    (hs_ball : norm (p.P25 / p.P35 - TK.poly canaryP witSC ((tR - (Pt.val canaryP witT0).re : Real) : Complex)",
        "      ((a2.im - (Pt.val canaryP witV0).re : Real) : Complex) []) <= (witRadS : Real) / 2 ^ canaryP)",
        "    (hv_near : TK.mem canaryP ((tR - (Pt.val canaryP witT0).re : Real) : Complex)",
        "      ((a2.im - (Pt.val canaryP witV0).re : Real) : Complex) [] (p.P15 / p.P35)",
        "      (TK.mk witVCand.co witVCand.ls (match evalBaseTV canaryP canaryK (Dev.mk witDx witDy []) false witT0 witV0 witBase with",
        "        | some bm => (match certCbrt canaryP canaryK (Dev.mk witDx witDy []) (evalRhoS canaryP canaryK (Dev.mk witDx witDy []) bm (TK.ballAt witSC witRadS)) witVCand with",
        "          | some vB => vB.e | none => 0)",
        "        | none => 0)))",
        "    (hu12_near : forall bm vB u12B, evalBaseTV canaryP canaryK (Dev.mk witDx witDy []) false witT0 witV0 witBase = some bm ->",
        "      certCbrt canaryP canaryK (Dev.mk witDx witDy []) (evalRhoS canaryP canaryK (Dev.mk witDx witDy []) bm (TK.ballAt witSC witRadS)) witVCand = some vB ->",
        "      certRsqrt canaryP canaryK (Dev.mk witDx witDy []) (evalT12 canaryP canaryK (Dev.mk witDx witDy []) bm (TK.ballAt witSC witRadS) vB) witU12Cand = some u12B ->",
        "      TK.mem canaryP ((tR - (Pt.val canaryP witT0).re : Real) : Complex) ((a2.im - (Pt.val canaryP witV0).re : Real) : Complex) []",
        "        ((p.P12 / p.P15) / (a2 * (p.P25 / p.P35))) u12B)",
        "    (hu13_near : forall bm vB u13B, evalBaseTV canaryP canaryK (Dev.mk witDx witDy []) false witT0 witV0 witBase = some bm ->",
        "      certCbrt canaryP canaryK (Dev.mk witDx witDy []) (evalRhoS canaryP canaryK (Dev.mk witDx witDy []) bm (TK.ballAt witSC witRadS)) witVCand = some vB ->",
        "      certRsqrt canaryP canaryK (Dev.mk witDx witDy []) (evalT13 canaryP canaryK (Dev.mk witDx witDy []) bm vB) witU13Cand = some u13B ->",
        "      TK.mem canaryP ((tR - (Pt.val canaryP witT0).re : Real) : Complex) ((a2.im - (Pt.val canaryP witV0).re : Real) : Complex) []",
        "        ((p.P13 / p.P15) / a3) u13B)",
        "    (hu23_near : forall bm u23B, evalBaseTV canaryP canaryK (Dev.mk witDx witDy []) false witT0 witV0 witBase = some bm ->",
        "      certRsqrt canaryP canaryK (Dev.mk witDx witDy []) (evalT23 canaryP canaryK (Dev.mk witDx witDy []) bm (TK.ballAt witSC witRadS)) witU23Cand = some u23B ->",
        "      TK.mem canaryP ((tR - (Pt.val canaryP witT0).re : Real) : Complex) ((a2.im - (Pt.val canaryP witV0).re : Real) : Complex) []",
        "        ((p.P23 / p.P15) * (p.P15 / p.P35) / (a2 * a3 * (p.P25 / p.P35))) u23B) : J7Inj p :=",
        "  checkSingleClassK3_TV_sound canary_witness_K3_chk hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart",
        "    htR_pos hu_eq hdx hdy hs_ball hv_near hu12_near hu13_near hu23_near",
        "",
        f"/-! ## Canary B: Full 108-Class PP Tile `(-3/8, -7/8)` in `D_+` (`h = 2^-{hexp}`, `TTRHypNK -> J7Inj`) -/",
        "theorem canary_pp_classes_chk : checkTileClassSubset canaryP canaryK canaryKd false ppTileCert ppTileCert.classes = true := by",
        "  change checkTileClassSubset canaryP canaryK canaryKd false ppTileCert (" + " ++ ".join(f"ppChunk{ci}" for ci in range(18)) + ") = true",
    ]
    expr = "canary_pp_chunk0_chk"
    for ci in range(1, 18):
        expr = f"(checkTileClassSubset_append canaryP canaryK canaryKd false ppTileCert _ _ {expr} canary_pp_chunk{ci}_chk)"
    lines += [
        f"  exact {expr}",
        "",
        "theorem canary_pp_tile_chk : checkPfaffTile canaryP canaryK canaryKd false ppTileCert = true :=",
        "  checkPfaffTile_of_struct_and_subset canaryP canaryK canaryKd false ppTileCert canary_pp_struct_chk canary_pp_classes_chk",
        "",
        "theorem canary_pp_tile_j7Inj {p : TTRPt} (hm : TTRMass p) (hh : TTRHypNK p)",
        "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
        "    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv false * a3 ^ 2)",
        "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
        "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
        "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
        "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
        "      sgv false * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
        "    (hdx : |a2.re - (Pt.val canaryP ppTileCert.u0).re| <= (ppTileCert.dx : Real) / 2 ^ canaryP)",
        "    (hdy : |a2.im - (Pt.val canaryP ppTileCert.v0).re| <= (ppTileCert.dy : Real) / 2 ^ canaryP) :",
        "    J7Inj p :=",
        "  checkPfaffTile_UV_sound canary_pp_tile_chk hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy",
        "",
        "theorem canary_pp_tile_TTRConcl {p : TTRPt} (hm : TTRMass p) (hh : TTRHyp p)",
        "    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))",
        "    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv false * a3 ^ 2)",
        "    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)",
        "    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)",
        "    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *",
        "      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +",
        "      sgv false * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)",
        "    (hdx : |a2.re - (Pt.val canaryP ppTileCert.u0).re| <= (ppTileCert.dx : Real) / 2 ^ canaryP)",
        "    (hdy : |a2.im - (Pt.val canaryP ppTileCert.v0).re| <= (ppTileCert.dy : Real) / 2 ^ canaryP) :",
        "    TTRConcl p :=",
        "  Or.inl (canary_pp_tile_j7Inj hm (ttrHypNK_of_ttrHyp hh) ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy)",
        "",
        "end Smale6AllMasses.C41PfaffCanary",
        "",
        "#print axioms Smale6AllMasses.C41PfaffCanary.canary_witness_K3_j7Inj",
        "#print axioms Smale6AllMasses.C41PfaffCanary.canary_pp_tile_j7Inj",
        "#print axioms Smale6AllMasses.C41PfaffCanary.canary_pp_tile_TTRConcl",
    ]
    text = "\n".join(lines) + "\n"
    assert all(ord(c) < 128 for c in text), "Non-ASCII found in generated Lean!"
    with open(f"{base_dir}/C41PfaffCanary_v1.lean", 'w') as f:
        f.write(text)
    print(f"Wrote C41PfaffCanary_v1.lean + Chk1..3 ({len(text)/1024:.1f} KiB, 0 non-ASCII)", flush=True)

if __name__ == '__main__':
    main()
