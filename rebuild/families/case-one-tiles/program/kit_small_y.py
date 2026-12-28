from collections import Counter
import kit_seven as V7
import mpmath as mp
import time

G, E, C1, XY6, TK = V7.G, V7.E, V7.C1, V7.XY6, V7.TK
P, K, ONE, SQRT3_HALF = V7.P, V7.K, V7.ONE, V7.SQRT3_HALF
def tk_c(n, neg=False): return TK.tk_cst(P, neg, n)
def tk_mul(Kv, D, a, b): return TK.tk_mul(P, Kv, D, a, b)
def tk_add(a, b): return TK.tk_add(a, b)
def tk_sub(a, b): return TK.tk_sub(a, b)
def tk_neg(a): return TK.tk_neg(a)
def tk_sq(Kv, D, a): return G.tk_sq(Kv, D, a)
def tk_cb(Kv, D, a): return G.tk_cube(Kv, D, a)
def to_cb(D, a): return C1.to_cb_xy(P, D, a)
def eval_base_y0(Kv, D, x0_pt, y0_pt, bn0):
    bm_v6, bc = XY6.eval_base_c1xy_v6(Kv, D, x0_pt, y0_pt, bn0)
    if bm_v6 is None: return None, None
    one = tk_c(1)
    x = bm_v6["a2"]; y = bm_v6["a3"]
    x2 = tk_sq(Kv, D, x); y2 = tk_sq(Kv, D, y)
    x3 = tk_mul(Kv, D, x, x2); y3 = tk_mul(Kv, D, y, y2)
    x4 = tk_sq(Kv, D, x2); y4 = tk_sq(Kv, D, y2); y6 = tk_sq(Kv, D, y3)
    den = tk_sub(y3, x3)
    iDen = G.cert_inv(Kv, D, den, bc["invDen"])
    if iDen is None: return None, None
    mu3h = tk_mul(Kv, D, tk_add(one, x3), iDen)
    w3h = tk_mul(Kv, D, mu3h, bm_v6["w1"])
    onemA2 = tk_sub(one, bm_v6["A2"]); onemA3 = tk_sub(one, bm_v6["A3"])
    x2my2 = tk_sub(x2, y2); mu2x2 = tk_mul(Kv, D, bm_v6["mu2"], x2)
    if not (G.cb_nz(to_cb(D, mu3h)) and G.cb_nz(to_cb(D, tk_sub(G.tk_pow4(Kv, D, bm_v6["A2"]), tk_sq(Kv, D, bm_v6["mu2"]))))):
        return None, None
    b = dict(bm=bm_v6, mu3h=mu3h, w3h=w3h, x2=x2, x3=x3, x4=x4, y2=y2, y3=y3, y4=y4, y6=y6,
             onemA2=onemA2, onemA3=onemA3, x2my2=x2my2, mu2x2=mu2x2)
    return b, bc
def drop_base_y0(Kd, D, b):
    return dict(bm=C1.drop_base_c1xy(Kd, D, b["bm"]),
                **{k: G.drop_order(Kd, D, b[k]) for k in ("mu3h","w3h","x2","x3","x4","y2","y3","y4","y6","onemA2","onemA3","x2my2","mu2x2")})
def eval_rho_near(Kv, D, b, S): return tk_add(tk_mul(Kv, D, b["mu2x2"], tk_cb(Kv, D, S)), b["mu3h"])
def eval_T12_near(Kv, D, b, S, V): return tk_mul(Kv, D, b["onemA2"], tk_add(tk_mul(Kv, D, b["x2"], tk_sq(Kv, D, S)), tk_sq(Kv, D, V)))
def eval_T13_near(Kv, D, b, V): return tk_mul(Kv, D, b["onemA3"], tk_add(tk_c(1), tk_sq(Kv, D, V)))
def eval_T23_near(Kv, D, b, S): return tk_mul(Kv, D, b["x2my2"], tk_sub(tk_c(1), tk_mul(Kv, D, b["x2"], tk_sq(Kv, D, S))))
def eval_ew_near(Kv, D, b, S, V, U12, U13, U23):
    S2 = tk_sq(Kv, D, S); S3 = tk_mul(Kv, D, S, S2)
    V2 = tk_sq(Kv, D, V); V3 = tk_mul(Kv, D, V, V2)
    U12_3 = tk_cb(Kv, D, U12); U13_3 = tk_cb(Kv, D, U13); U23_3 = tk_cb(Kv, D, U23)
    t1 = tk_mul(Kv, D, tk_mul(Kv, D, b["y2"], S),
                tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, V3, U12_3), U23_3), tk_sub(tk_mul(Kv, D, b["x4"], S2), V2)))
    t2 = tk_mul(Kv, D, b["bm"]["a2"],
                tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, V3, U13_3), tk_mul(Kv, D, tk_mul(Kv, D, b["x3"], S3), U23_3)), tk_sub(b["y2"], V2)))
    return tk_sub(t1, t2)
def eval_dew_near(Kv, D, b, S, V, U12, U13, U23):
    c2 = tk_c(2); c3 = tk_c(3)
    S2 = tk_sq(Kv, D, S); S3 = tk_mul(Kv, D, S, S2)
    V2 = tk_sq(Kv, D, V); V3 = tk_mul(Kv, D, V, V2)
    U12_2 = tk_sq(Kv, D, U12); U12_3 = tk_mul(Kv, D, U12, U12_2)
    U13_2 = tk_sq(Kv, D, U13); U13_3 = tk_mul(Kv, D, U13, U13_2)
    U23_2 = tk_sq(Kv, D, U23); U23_3 = tk_mul(Kv, D, U23, U23_2)
    inv3V2 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c3, V2))
    if inv3V2 is None: return None
    qV3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, b["mu2x2"]), S2)
    qV = tk_mul(Kv, D, qV3, inv3V2)
    qS2 = tk_mul(Kv, D, c2, S); qS3 = tk_mul(Kv, D, c3, S2)
    qV2 = tk_mul(Kv, D, tk_mul(Kv, D, c2, V), qV)
    qT12 = tk_mul(Kv, D, b["onemA2"], tk_add(tk_mul(Kv, D, b["x2"], qS2), qV2))
    qT13 = tk_mul(Kv, D, b["onemA3"], qV2)
    qT23 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, b["x2my2"], b["x2"]), qS2))
    inv2U12 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U12))
    inv2U13 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U13))
    inv2U23 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U23))
    if inv2U12 is None or inv2U13 is None or inv2U23 is None: return None
    qU12 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U12_2), inv2U12), qT12))
    qU13 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U13_2), inv2U13), qT13))
    qU23 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U23_2), inv2U23), qT23))
    qU12_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U12_2), qU12)
    qU13_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U13_2), qU13)
    qU23_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U23_2), qU23)
    P1 = tk_sub(tk_mul(Kv, D, V3, U12_3), U23_3)
    qP1 = tk_sub(tk_add(tk_mul(Kv, D, qV3, U12_3), tk_mul(Kv, D, V3, qU12_3)), qU23_3)
    Q1 = tk_sub(tk_mul(Kv, D, b["x4"], S2), V2); qQ1 = tk_sub(tk_mul(Kv, D, b["x4"], qS2), qV2)
    P1Q1 = tk_mul(Kv, D, P1, Q1); qP1Q1 = tk_add(tk_mul(Kv, D, qP1, Q1), tk_mul(Kv, D, P1, qQ1))
    qT1 = tk_mul(Kv, D, b["y2"], tk_add(P1Q1, tk_mul(Kv, D, S, qP1Q1)))
    P2 = tk_sub(tk_mul(Kv, D, V3, U13_3), tk_mul(Kv, D, tk_mul(Kv, D, b["x3"], S3), U23_3))
    qP2 = tk_sub(tk_add(tk_mul(Kv, D, qV3, U13_3), tk_mul(Kv, D, V3, qU13_3)),
                 tk_mul(Kv, D, b["x3"], tk_add(tk_mul(Kv, D, qS3, U23_3), tk_mul(Kv, D, S3, qU23_3))))
    Q2 = tk_sub(b["y2"], V2); qQ2 = tk_neg(qV2)
    qT2 = tk_mul(Kv, D, b["bm"]["a2"], tk_add(tk_mul(Kv, D, qP2, Q2), tk_mul(Kv, D, P2, qQ2)))
    return tk_sub(qT1, qT2)
def eval_N3_near(Kv, D, b, S):
    return tk_mul(Kv, D, tk_mul(Kv, D, b["x2"], b["mu3h"]), tk_sub(tk_c(1), tk_mul(Kv, D, b["y3"], tk_cb(Kv, D, S))))
def eval_N5_near(Kv, D, b, S, V, U12, U13, U23):
    V3 = tk_cb(Kv, D, V); S3 = tk_cb(Kv, D, S); x3S3 = tk_mul(Kv, D, b["x3"], S3)
    Q12 = tk_mul(Kv, D, V3, tk_mul(Kv, D, x3S3, tk_cb(Kv, D, U12)))
    Q13 = tk_mul(Kv, D, V3, tk_cb(Kv, D, U13))
    Q23 = tk_mul(Kv, D, x3S3, tk_cb(Kv, D, U23))
    bm = b["bm"]
    return tk_add(tk_add(tk_mul(Kv, D, tk_mul(Kv, D, bm["A2"], bm["A3"]), tk_sub(Q12, Q13)),
                         tk_mul(Kv, D, bm["A2"], tk_sub(Q13, Q23))),
                  tk_mul(Kv, D, bm["A3"], tk_sub(Q23, Q12)))
def eval_N5_near_exact(Kv, D, b, S, V, U12, U13, U23):
    S2 = tk_sq(Kv, D, S); S3 = tk_mul(Kv, D, S, S2)
    V2 = tk_sq(Kv, D, V); V3 = tk_mul(Kv, D, V, V2)
    U12_3 = tk_cb(Kv, D, U12); U13_3 = tk_cb(Kv, D, U13); U23_3 = tk_cb(Kv, D, U23)
    x3S3 = tk_mul(Kv, D, b["x3"], S3)
    Q12 = tk_mul(Kv, D, V3, tk_mul(Kv, D, x3S3, U12_3))
    Q13 = tk_mul(Kv, D, V3, U13_3); Q23 = tk_mul(Kv, D, x3S3, U23_3)
    fac = tk_mul(Kv, D, b["bm"]["a2"], tk_sub(b["y2"], V2))
    tA = tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, b["x2"], tk_sub(Q12, Q13)), tk_sub(Q23, Q12)), fac)
    tB = tk_mul(Kv, D, tk_mul(Kv, D, b["x2"], S),
                tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, V3, U12_3), U23_3), tk_sub(tk_mul(Kv, D, b["x4"], S2), V2)))
    return tk_sub(tA, tB), fac
def eval_spot_near(Kv, D, b, S, V, U12, U13, U23):
    bm = b["bm"]
    n3 = eval_N3_near(Kv, D, b, S); n5 = eval_N5_near(Kv, D, b, S, V, U12, U13, U23)
    p12 = tk_mul(Kv, D, tk_mul(Kv, D, bm["a2"], S), U12)
    p23v = tk_mul(Kv, D, tk_mul(Kv, D, bm["a2"], S), U23)
    sum1 = tk_add(tk_add(tk_mul(Kv, D, tk_mul(Kv, D, bm["mu2"], V), p12),
                         tk_mul(Kv, D, tk_mul(Kv, D, bm["mu3"], V), U13)),
                  tk_mul(Kv, D, tk_mul(Kv, D, bm["mu2"], bm["mu3"]), p23v))
    sum2 = tk_add(tk_add(V, tk_mul(Kv, D, bm["mu2"], S)), b["mu3h"])
    return tk_add(tk_mul(Kv, D, n3, sum1), tk_mul(Kv, D, tk_mul(Kv, D, bm["mu3"], n5), sum2))
def eval_e3d_hold_near(Kv, D, b, S, V, U12, U13, U23):
    bm = b["bm"]; one = tk_c(1)
    S2 = tk_sq(Kv, D, S); V2 = tk_sq(Kv, D, V); V3 = tk_mul(Kv, D, V, V2)
    U12_3 = tk_cb(Kv, D, U12); U13_3 = tk_cb(Kv, D, U13); U23_3 = tk_cb(Kv, D, U23)
    N3N = eval_N3_near(Kv, D, b, S); N5N = eval_N5_near(Kv, D, b, S, V, U12, U13, U23)
    n3Nc = G.tk_conj(N3N)
    C1N = tk_add(tk_add(tk_mul(Kv, D, bm["w1"], S2), tk_mul(Kv, D, bm["w2"], V2)),
                 tk_mul(Kv, D, tk_mul(Kv, D, bm["w3"], b["y2"]), tk_mul(Kv, D, S2, V2)))
    t1 = tk_mul(Kv, D, tk_mul(Kv, D, N3N, tk_mul(Kv, D, bm["w2"], b["onemA2"])), tk_mul(Kv, D, b["x3"], U12_3))
    t2 = tk_mul(Kv, D, tk_mul(Kv, D, bm["w3"], tk_mul(Kv, D, bm["A2"], b["onemA3"])), U13_3)
    t3a = tk_mul(Kv, D, tk_mul(Kv, D, bm["A3"], tk_sub(bm["A2"], one)), tk_mul(Kv, D, V3, tk_mul(Kv, D, b["x3"], U12_3)))
    t3b = tk_mul(Kv, D, tk_sub(bm["A3"], bm["A2"]), tk_mul(Kv, D, b["x3"], U23_3))
    Z1N = tk_add(tk_add(t1, t2), tk_mul(Kv, D, bm["w3"], tk_add(t3a, t3b)))
    E3N = tk_mul(Kv, D, tk_cb(Kv, D, C1N), tk_mul(Kv, D, tk_sq(Kv, D, Z1N), tk_sq(Kv, D, n3Nc)))
    Rh0 = G.tk_normSq(Kv, D, N3N)
    w3Q0 = tk_mul(Kv, D, bm["w3"], G.tk_re(tk_mul(Kv, D, N5N, n3Nc)))
    w32S0 = tk_mul(Kv, D, tk_sq(Kv, D, bm["w3"]), G.tk_normSq(Kv, D, N5N))
    uM = tk_add(tk_add(tk_mul(Kv, D, bm["w1"], bm["w2"]), tk_mul(Kv, D, bm["w1"], bm["w3"])), tk_mul(Kv, D, bm["w2"], bm["w3"]))
    lhs = tk_mul(Kv, D, G.tk_re(E3N), tk_add(Rh0, tk_mul(Kv, D, tk_c(9), w3Q0)))
    rhs = tk_cb(Kv, D, tk_add(tk_add(tk_mul(Kv, D, uM, Rh0), tk_mul(Kv, D, tk_c(9), w3Q0)), tk_mul(Kv, D, tk_c(24), w32S0)))
    return E3N, tk_sub(lhs, rhs)
def eval_rho_far(Kv, D, b, r): return tk_add(b["mu2x2"], tk_mul(Kv, D, tk_mul(Kv, D, b["mu3h"], b["y6"]), tk_cb(Kv, D, r)))
def eval_T12_far(Kv, D, b, q): return tk_mul(Kv, D, b["onemA2"], tk_add(b["x2"], tk_sq(Kv, D, q)))
def eval_T13_far(Kv, D, b, r, q): return tk_mul(Kv, D, b["onemA3"], tk_add(tk_mul(Kv, D, b["y4"], tk_sq(Kv, D, r)), tk_sq(Kv, D, q)))
def eval_T23_far(Kv, D, b, r): return tk_mul(Kv, D, b["x2my2"], tk_sub(tk_mul(Kv, D, b["y4"], tk_sq(Kv, D, r)), b["x2"]))
def eval_ew_far(Kv, D, b, r, q, U12, U13, U23):
    r2 = tk_sq(Kv, D, r); r3 = tk_mul(Kv, D, r, r2)
    q2 = tk_sq(Kv, D, q); q3 = tk_mul(Kv, D, q, q2)
    U12_3 = tk_cb(Kv, D, U12); U13_3 = tk_cb(Kv, D, U13); U23_3 = tk_cb(Kv, D, U23)
    y6r2 = tk_mul(Kv, D, b["y6"], r2); y6r3 = tk_mul(Kv, D, b["y6"], r3)
    t1 = tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, q3, U12_3), tk_mul(Kv, D, y6r3, U23_3)), tk_sub(b["x4"], q2))
    t2 = tk_mul(Kv, D, tk_mul(Kv, D, b["bm"]["a2"], r),
                tk_mul(Kv, D, tk_sub(tk_mul(Kv, D, q3, U13_3), tk_mul(Kv, D, b["x3"], U23_3)), tk_sub(y6r2, q2)))
    return tk_sub(t1, t2)
def eval_dew_far(Kv, D, b, r, q, U12, U13, U23):
    c2 = tk_c(2); c3 = tk_c(3)
    r2 = tk_sq(Kv, D, r); r3 = tk_mul(Kv, D, r, r2)
    q2 = tk_sq(Kv, D, q); q3 = tk_mul(Kv, D, q, q2)
    U12_2 = tk_sq(Kv, D, U12); U12_3 = tk_mul(Kv, D, U12, U12_2)
    U13_2 = tk_sq(Kv, D, U13); U13_3 = tk_mul(Kv, D, U13, U13_2)
    U23_2 = tk_sq(Kv, D, U23); U23_3 = tk_mul(Kv, D, U23, U23_2)
    inv3q2 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c3, q2))
    if inv3q2 is None: return None
    mu3hy6 = tk_mul(Kv, D, b["mu3h"], b["y6"])
    qq3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, mu3hy6), r2)
    qq = tk_mul(Kv, D, qq3, inv3q2)
    qr2 = tk_mul(Kv, D, c2, r); qr3 = tk_mul(Kv, D, c3, r2)
    qq2 = tk_mul(Kv, D, tk_mul(Kv, D, c2, q), qq)
    qT12 = tk_mul(Kv, D, b["onemA2"], qq2)
    qT13 = tk_mul(Kv, D, b["onemA3"], tk_add(tk_mul(Kv, D, b["y4"], qr2), qq2))
    qT23 = tk_mul(Kv, D, tk_mul(Kv, D, b["x2my2"], b["y4"]), qr2)
    inv2U12 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U12))
    inv2U13 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U13))
    inv2U23 = TK.tk_inv(P, Kv, D, tk_mul(Kv, D, c2, U23))
    if inv2U12 is None or inv2U13 is None or inv2U23 is None: return None
    qU12 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U12_2), inv2U12), qT12))
    qU13 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U13_2), inv2U13), qT13))
    qU23 = tk_neg(tk_mul(Kv, D, tk_mul(Kv, D, tk_sq(Kv, D, U23_2), inv2U23), qT23))
    qU12_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U12_2), qU12)
    qU13_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U13_2), qU13)
    qU23_3 = tk_mul(Kv, D, tk_mul(Kv, D, c3, U23_2), qU23)
    y6r2 = tk_mul(Kv, D, b["y6"], r2); y6r3 = tk_mul(Kv, D, b["y6"], r3)
    qy6r2 = tk_mul(Kv, D, b["y6"], qr2); qy6r3 = tk_mul(Kv, D, b["y6"], qr3)
    P1 = tk_sub(tk_mul(Kv, D, q3, U12_3), tk_mul(Kv, D, y6r3, U23_3))
    qP1 = tk_sub(tk_add(tk_mul(Kv, D, qq3, U12_3), tk_mul(Kv, D, q3, qU12_3)),
                 tk_add(tk_mul(Kv, D, qy6r3, U23_3), tk_mul(Kv, D, y6r3, qU23_3)))
    Q1 = tk_sub(b["x4"], q2); qQ1 = tk_neg(qq2)
    qT1 = tk_add(tk_mul(Kv, D, qP1, Q1), tk_mul(Kv, D, P1, qQ1))
    P2 = tk_sub(tk_mul(Kv, D, q3, U13_3), tk_mul(Kv, D, b["x3"], U23_3))
    qP2 = tk_sub(tk_add(tk_mul(Kv, D, qq3, U13_3), tk_mul(Kv, D, q3, qU13_3)), tk_mul(Kv, D, b["x3"], qU23_3))
    Q2 = tk_sub(y6r2, q2); qQ2 = tk_sub(qy6r2, qq2)
    P2Q2 = tk_mul(Kv, D, P2, Q2); qP2Q2 = tk_add(tk_mul(Kv, D, qP2, Q2), tk_mul(Kv, D, P2, qQ2))
    qT2 = tk_mul(Kv, D, b["bm"]["a2"], tk_add(P2Q2, tk_mul(Kv, D, r, qP2Q2)))
    return tk_sub(qT1, qT2)
def eval_N3_far(Kv, D, b, r):
    return tk_mul(Kv, D, b["x2"], tk_sub(tk_mul(Kv, D, b["y3"], tk_cb(Kv, D, r)), tk_c(1)))
def eval_N5_far(Kv, D, b, r, q, U12, U13, U23):
    q3 = tk_cb(Kv, D, q); y4r3 = tk_mul(Kv, D, b["y4"], tk_cb(Kv, D, r))
    Q12 = tk_mul(Kv, D, q3, tk_mul(Kv, D, b["x3"], tk_cb(Kv, D, U12)))
    Q13h = tk_mul(Kv, D, q3, tk_mul(Kv, D, y4r3, tk_cb(Kv, D, U13)))
    Q23h = tk_mul(Kv, D, b["x3"], tk_mul(Kv, D, y4r3, tk_cb(Kv, D, U23)))
    return tk_sub(tk_sub(tk_mul(Kv, D, b["x2"], tk_sub(Q12, tk_mul(Kv, D, b["y2"], Q13h))),
                         tk_mul(Kv, D, b["x2"], tk_sub(Q13h, Q23h))),
                  tk_sub(tk_mul(Kv, D, b["y2"], Q23h), Q12))
def eval_hold_far(Kv, D, b, rf, q, U12, U13, U23):
    bm = b["bm"]
    q2 = tk_sq(Kv, D, q); rf2 = tk_sq(Kv, D, rf)
    U12_3 = tk_cb(Kv, D, U12); U13_3 = tk_cb(Kv, D, U13); U23_3 = tk_cb(Kv, D, U23)
    N3F = tk_mul(Kv, D, b["mu3h"], eval_N3_far(Kv, D, b, rf))
    N5F = eval_N5_far(Kv, D, b, rf, q, U12, U13, U23)
    n3Fc = G.tk_conj(N3F)
    C1F = tk_add(tk_mul(Kv, D, bm["a3"], tk_mul(Kv, D, tk_add(bm["w1"], tk_mul(Kv, D, bm["w2"], q2)), rf2)),
                 tk_mul(Kv, D, b["w3h"], q2))
    t1 = tk_mul(Kv, D, b["onemA2"], tk_mul(Kv, D, b["x3"], U12_3))
    t2 = tk_mul(Kv, D, tk_mul(Kv, D, bm["A2"], b["onemA3"]), tk_mul(Kv, D, bm["a3"], U13_3))
    t3 = tk_mul(Kv, D, tk_sub(bm["A3"], bm["A2"]), tk_mul(Kv, D, tk_mul(Kv, D, b["x3"], bm["a3"]), U23_3))
    Z1F = tk_mul(Kv, D, b["w3h"], tk_add(tk_add(t1, t2), t3))
    E3F = tk_mul(Kv, D, tk_cb(Kv, D, C1F), tk_mul(Kv, D, tk_sq(Kv, D, Z1F), tk_sq(Kv, D, n3Fc)))
    Rh0 = G.tk_normSq(Kv, D, N3F)
    w3Q0 = tk_mul(Kv, D, b["w3h"], G.tk_re(tk_mul(Kv, D, N5F, n3Fc)))
    w32S0 = tk_mul(Kv, D, tk_sq(Kv, D, b["w3h"]), G.tk_normSq(Kv, D, N5F))
    uM = tk_add(tk_add(tk_mul(Kv, D, bm["w1"], bm["w2"]), tk_mul(Kv, D, bm["w1"], bm["w3"])), tk_mul(Kv, D, bm["w2"], bm["w3"]))
    lhs = tk_mul(Kv, D, tk_mul(Kv, D, b["y3"], G.tk_re(E3F)), tk_add(Rh0, tk_mul(Kv, D, tk_c(9), w3Q0)))
    rhs = tk_cb(Kv, D, tk_add(tk_add(tk_mul(Kv, D, uM, Rh0), tk_mul(Kv, D, tk_c(9), w3Q0)), tk_mul(Kv, D, tk_c(24), w32S0)))
    return tk_sub(lhs, rhs)
def eval_p53_y0(Kv, D, b, is_near, is_main, z, w, U12, U13, U23):
    if is_near:
        n3c = G.tk_conj(eval_N3_near(Kv, D, b, z))
        if is_main:
            n5ex, fac = eval_N5_near_exact(Kv, D, b, z, w, U12, U13, U23)
            if G.cb_nz(to_cb(D, fac)):
                return tk_mul(Kv, D, tk_mul(Kv, D, n5ex, G.tk_conj(fac)), n3c)
        return tk_mul(Kv, D, eval_N5_near(Kv, D, b, z, w, U12, U13, U23), n3c)
    else:
        n3c = G.tk_conj(eval_N3_far(Kv, D, b, z))
        return tk_mul(Kv, D, eval_N5_far(Kv, D, b, z, w, U12, U13, U23), n3c)
def pick_y0_sign_kill(Kd, D, b, bD, is_near, is_main, realOK, zK, wK, U12K, U13K, U23K, zD, wD, U12D, U13D, U23D, p53D):
    if is_near and realOK and G.cb_nz(to_cb(D, eval_spot_near(Kd, D, bD, zD, wD, U12D, U13D, U23D))):
        return ("realUniqueNear",)
    cb = to_cb(D, p53D)
    if G.cb_imNz(cb): return ("imNzN5N3",)
    if G.cb_reNeg(cb): return ("reNegN5N3",)
    invWC = G.make_inv_cand(Kd, D, wD)
    iw = G.cert_inv(Kd, D, wD, invWC)
    if iw is not None and C1.cb_im_neg(to_cb(D, tk_mul(Kd, D, zD, iw) if is_near else iw)):
        return ("imNegSV", invWC)
    if is_near:
        E3N, hN = eval_e3d_hold_near(Kd, D, bD, zD, wD, U12D, U13D, U23D)
        if G.cb_notNonnegReal(to_cb(D, E3N)): return ("e3dNear",)
        if G.cb_reNeg(to_cb(D, hN)): return ("holdNear",)
    else:
        if G.cb_reNeg(to_cb(D, eval_hold_far(Kd, D, bD, zD, wD, U12D, U13D, U23D))):
            return ("holdFar",)

    p53K = eval_p53_y0(K, D, b, is_near, is_main, zK, wK, U12K, U13K, U23K)
    cbK = to_cb(D, p53K)
    if G.cb_imNz(cbK): return ("imNzN5N3_K",)
    if G.cb_reNeg(cbK): return ("reNegN5N3_K",)
    return None
def pick_y0_branch_kill(Kd, D, b, bD, is_near, zK, wK, U12K, U13K, U23K, zD, wD, U12D, U13D, U23D):
    ew = eval_ew_near(Kd, D, bD, zD, wD, U12D, U13D, U23D) if is_near else eval_ew_far(Kd, D, bD, zD, wD, U12D, U13D, U23D)
    if G.cb_nz(to_cb(D, ew)): return ("ewNz",)
    p53 = eval_p53_y0(Kd, D, bD, is_near, False, zD, wD, U12D, U13D, U23D)
    if G.cb_imNz(to_cb(D, p53)): return ("imNz",)
    kp = pick_y0_sign_kill(Kd, D, b, bD, is_near, False, False, zK, wK, U12K, U13K, U23K, zD, wD, U12D, U13D, U23D, p53)
    km = pick_y0_sign_kill(Kd, D, b, bD, is_near, False, False, zK, wK, tk_neg(U12K), tk_neg(U13K), tk_neg(U23K),
                           zD, wD, tk_neg(U12D), tk_neg(U13D), tk_neg(U23D), tk_neg(p53))
    if kp is not None and km is not None:
        return ("signs", kp, km)
    return None
def fit_y0_newton(b, is_near, rt):
    D0 = (0, 0, [])
    z0, w0, U12_0, U13_0, U23_0 = rt
    zC = TK.tk_ofPt(E.pt_of_mpc(z0))
    def trunc_b(deg):
        bm_d = {k: (v if not isinstance(v, tuple) else (v[0][:deg+1], [], 0)) for k, v in b["bm"].items()}
        out = dict(bm=bm_d)
        for k, v in b.items():
            if k != "bm": out[k] = (v[0][:deg+1], [], 0)
        return out
    for deg in (1, 2, 4, K):
        deg = min(deg, K)
        bd = trunc_b(deg); zd = (zC[0][:deg+1], [], 0)
        if is_near:
            wC = G.make_cbrt_cand(deg, eval_rho_near(deg, D0, bd, zd), w0)
            U12C = G.make_rsqrt_cand(deg, eval_T12_near(deg, D0, bd, zd, wC), U12_0)
            U13C = G.make_rsqrt_cand(deg, eval_T13_near(deg, D0, bd, wC), U13_0)
            U23C = G.make_rsqrt_cand(deg, eval_T23_near(deg, D0, bd, zd), U23_0)
            ewC = eval_ew_near(deg, D0, bd, zd, wC, U12C, U13C, U23C)
            dEw = eval_dew_near(deg, D0, bd, zd, wC, U12C, U13C, U23C)
        else:
            wC = G.make_cbrt_cand(deg, eval_rho_far(deg, D0, bd, zd), w0)
            U12C = G.make_rsqrt_cand(deg, eval_T12_far(deg, D0, bd, wC), U12_0)
            U13C = G.make_rsqrt_cand(deg, eval_T13_far(deg, D0, bd, zd, wC), U13_0)
            U23C = G.make_rsqrt_cand(deg, eval_T23_far(deg, D0, bd, zd), U23_0)
            ewC = eval_ew_far(deg, D0, bd, zd, wC, U12C, U13C, U23C)
            dEw = eval_dew_far(deg, D0, bd, zd, wC, U12C, U13C, U23C)
        if dEw is None: return None
        aInv = G.make_inv_cand(deg, D0, dEw)
        step = tk_mul(deg, D0, aInv, ewC)
        zC = (tk_sub(zd, step)[0], [], 0)
    return zC
def build_y0_class_cert(Kd, D, b, bD, is_near, rt):
    z0, w0, U12_0, U13_0, U23_0 = rt
    is_real_rt = (abs(z0.imag) < mp.mpf("1e-10") and abs(w0.imag) < mp.mpf("1e-10") and
                  abs(U12_0.imag) < mp.mpf("1e-10") and abs(U13_0.imag) < mp.mpf("1e-10") and abs(U23_0.imag) < mp.mpf("1e-10"))
    zC = fit_y0_newton(b, is_near, rt)
    if zC is None: return None, "fit"
    if is_real_rt: zC = C1.tk_re_only(zC)
    evRho = eval_rho_near if is_near else eval_rho_far
    evT12 = (lambda Kv, bb, z, w: eval_T12_near(Kv, D, bb, z, w)) if is_near else (lambda Kv, bb, z, w: eval_T12_far(Kv, D, bb, w))
    evT13 = (lambda Kv, bb, z, w: eval_T13_near(Kv, D, bb, w)) if is_near else (lambda Kv, bb, z, w: eval_T13_far(Kv, D, bb, z, w))
    evT23 = eval_T23_near if is_near else eval_T23_far
    evEw = eval_ew_near if is_near else eval_ew_far
    evDew = eval_dew_near if is_near else eval_dew_far

    rho0 = evRho(K, D, b, zC)
    wC = G.make_cbrt_cand(K, rho0, w0)
    if is_real_rt: wC = C1.tk_re_only(wC)
    w0m = G.cert_cbrt(K, D, rho0, wC)
    if w0m is None: return None, "w0"
    U12C = G.make_rsqrt_cand(K, evT12(K, b, zC, w0m), U12_0)
    U13C = G.make_rsqrt_cand(K, evT13(K, b, zC, w0m), U13_0)
    U23C = G.make_rsqrt_cand(K, evT23(K, D, b, zC), U23_0)
    if is_real_rt:
        U12C = C1.tk_re_only(U12C); U13C = C1.tk_re_only(U13C); U23C = C1.tk_re_only(U23C)
    U12_0m = G.cert_rsqrt(K, D, evT12(K, b, zC, w0m), U12C)
    U13_0m = G.cert_rsqrt(K, D, evT13(K, b, zC, w0m), U13C)
    U23_0m = G.cert_rsqrt(K, D, evT23(K, D, b, zC), U23C)
    if not (U12_0m and U13_0m and U23_0m): return None, "U0"
    ew0 = evEw(K, D, b, zC, w0m, U12_0m, U13_0m, U23_0m)
    dEw0 = evDew(K, D, b, zC, w0m, U12_0m, U13_0m, U23_0m)
    if dEw0 is None: return None, "dEw0"
    aInv = G.make_inv_cand(K, D, dEw0)
    aInvD = G.drop_order(Kd, D, aInv)
    b0 = G.cb_up(to_cb(D, tk_mul(K, D, aInv, ew0)))
    rad = max(1, b0 * 4)
    ok_kraw = False
    zB = wB = U12B = U13B = U23B = None
    for _ in range(5):
        zB = TK.tk_ballAt(zC, rad)
        wB = G.cert_cbrt(K, D, evRho(K, D, b, zB), wC)
        if wB is None: rad *= 2; continue
        U12B = G.cert_rsqrt(K, D, evT12(K, b, zB, wB), U12C)
        U13B = G.cert_rsqrt(K, D, evT13(K, b, zB, wB), U13C)
        U23B = G.cert_rsqrt(K, D, evT23(K, D, b, zB), U23C)
        if not (U12B and U13B and U23B): rad *= 2; continue
        zBD, wBD = G.drop_order(Kd, D, zB), G.drop_order(Kd, D, wB)
        if not (G.cb_nz(to_cb(D, wBD)) and (is_near or G.cb_nz(to_cb(D, zBD)))):
            rad *= 2; continue
        U12BD, U13BD, U23BD = G.drop_order(Kd, D, U12B), G.drop_order(Kd, D, U13B), G.drop_order(Kd, D, U23B)
        dEwB = evDew(Kd, D, bD, zBD, wBD, U12BD, U13BD, U23BD)
        if dEwB is None: rad *= 2; continue
        q = G.cb_up(to_cb(D, tk_sub(tk_c(1), tk_mul(Kd, D, aInvD, dEwB))))
        if q < ONE and b0 * ONE + q * rad < rad * ONE:
            ok_kraw = True; break
        rad = max(rad * 2, b0 * 8)
    if not ok_kraw: return None, "kraw"
    realOK = (C1.tk_all_real(zC) and C1.tk_all_real(wC) and C1.tk_all_real(U12C) and C1.tk_all_real(U13C) and C1.tk_all_real(U23C))
    p53D = eval_p53_y0(Kd, D, bD, is_near, True, zBD, wBD, U12BD, U13BD, U23BD)
    kp = pick_y0_sign_kill(Kd, D, b, bD, is_near, True, realOK, zB, wB, U12B, U13B, U23B, zBD, wBD, U12BD, U13BD, U23BD, p53D)
    km = pick_y0_sign_kill(Kd, D, b, bD, is_near, True, realOK, zB, wB, tk_neg(U12B), tk_neg(U13B), tk_neg(U23B),
                           zBD, wBD, tk_neg(U12BD), tk_neg(U13BD), tk_neg(U23BD), tk_neg(p53D))
    if not (kp and km): return None, f"kill({kp},{km})"
    o11_pm = pick_y0_branch_kill(Kd, D, b, bD, is_near, zB, wB, U12B, tk_neg(U13B), U23B, zBD, wBD, U12BD, tk_neg(U13BD), U23BD)
    o11_mp = pick_y0_branch_kill(Kd, D, b, bD, is_near, zB, wB, tk_neg(U12B), U13B, U23B, zBD, wBD, tk_neg(U12BD), U13BD, U23BD)
    o11_mm = pick_y0_branch_kill(Kd, D, b, bD, is_near, zB, wB, tk_neg(U12B), tk_neg(U13B), U23B, zBD, wBD, tk_neg(U12BD), tk_neg(U13BD), U23BD)
    if not (o11_pm and o11_mp and o11_mm): return None, "o11"
    return dict(zC=zC, radZ=rad, aInv=aInv, wCand=wC, u12Cand=U12C, u13Cand=U13C, u23Cand=U23C,
                killPlus=kp, killMinus=km, o11_pm=o11_pm, o11_mp=o11_mp, o11_mm=o11_mm, _zB=zB, _wB=wB), "ok"
def solve_12_far_exact(x, y):
    bn = C1.base_num_c1("XY", x, y)
    mu2, mu3h, A2, A3 = bn["mu2"], bn["mu3"] / y, bn["A2"], bn["A3"]
    w1 = mp.exp(2j * mp.pi / 3)
    q0_base = mp.cbrt(mu2 * x * x)
    far = []
    for k in range(3):
        q0 = q0_base * (w1**k)
        r12 = 1/mp.sqrt((1-A2)*(x*x+q0*q0)); r13 = 1/mp.sqrt((1-A3)*(q0*q0)); r23 = 1/mp.sqrt((x*x-y*y)*(-x*x))
        for s12 in (1, -1):
            for s13 in (1, -1):
                U12, U13, U23 = s12*r12, s13*r13, r23
                r = -(q0 * U12**3 * (x**4 - q0**2)) / (x * (q0**3 * U13**3 - x**3 * U23**3))
                q = q0
                for _ in range(10):
                    q = min((mp.cbrt(mu2*x*x + mu3h*(y**6)*(r**3))*(w1**j) for j in range(3)), key=lambda z: abs(z - q))
                    T12 = (1-A2)*(x*x+q*q); T13 = (1-A3)*((y**4)*r*r+q*q); T23 = (x*x-y*y)*((y**4)*r*r-x*x)
                    U12 = min((1/mp.sqrt(T12), -1/mp.sqrt(T12)), key=lambda z: abs(z - U12))
                    U13 = min((1/mp.sqrt(T13), -1/mp.sqrt(T13)), key=lambda z: abs(z - U13))
                    U23 = min((1/mp.sqrt(T23), -1/mp.sqrt(T23)), key=lambda z: abs(z - U23))
                    def f_far(rv, qv, u12v, u13v, u23v):
                        return (qv**3*u12v**3 - y**6*rv**3*u23v**3)*(x**4 - qv**2) - x*rv*(qv**3*u13v**3 - x**3*u23v**3)*(y**6*rv**2 - qv**2)
                    f0 = f_far(r, q, U12, U13, U23)
                    h = mp.mpf("1e-30"); r2 = r + h
                    q2 = min((mp.cbrt(mu2*x*x + mu3h*(y**6)*(r2**3))*(w1**j) for j in range(3)), key=lambda z: abs(z - q))
                    u12_2 = min((1/mp.sqrt((1-A2)*(x*x+q2*q2)), -1/mp.sqrt((1-A2)*(x*x+q2*q2))), key=lambda z: abs(z - U12))
                    u13_2 = min((1/mp.sqrt((1-A3)*((y**4)*r2*r2+q2*q2)), -1/mp.sqrt((1-A3)*((y**4)*r2*r2+q2*q2))), key=lambda z: abs(z - U13))
                    u23_2 = min((1/mp.sqrt((x*x-y*y)*((y**4)*r2*r2-x*x)), -1/mp.sqrt((x*x-y*y)*((y**4)*r2*r2-x*x))), key=lambda z: abs(z - U23))
                    r -= f0 / ((f_far(r2, q2, u12_2, u13_2, u23_2) - f0) / h)
                far.append((r, q, U12, U13, U23))
    return far
def solve_120_y0(x, y):
    with mp.workdps(140):
        bn = C1.base_num_c1("XY", x, y)
        mu2, mu3, A2, A3 = bn["mu2"], bn["mu3"], bn["A2"], bn["A3"]
        mu3h = mu3 / y; w1 = mp.exp(2j * mp.pi / 3)
        far = solve_12_far_exact(x, y)
        far_S = [1 / (y*y * rt[0]) for rt in far]
        c_scale = abs(-(1 + x**3) / x**3)**(mp.mpf(1)/3)
        R = max(mp.mpf("1.5"), c_scale * mp.mpf("1.15"))
        Nfft = 128
        pts = [R * mp.exp(2j * mp.pi * k / Nfft) for k in range(Nfft)]
        vals = []
        for Sk in pts:
            sk = y * Sk; rho = -(mu2 * A2 * sk**3 + mu3 * A3); v0 = mp.cbrt(rho)
            nv = (E.main_homog_val(A2, A3, mu2, mu3, sk, v0) *
                  E.main_homog_val(A2, A3, mu2, mu3, sk, w1*v0) *
                  E.main_homog_val(A2, A3, mu2, mu3, sk, w1*w1*v0))
            denom = mp.mpf(1)
            for Sf in far_S: denom *= (Sk - Sf)
            vals.append(nv / denom)
        coeffs = [sum(vals[k] * (pts[k]**(-j)) for k in range(Nfft)) / Nfft for j in range(109)]
        S_rts = mp.polyroots(list(reversed(coeffs)), maxsteps=1500, extraprec=120)
        near = []
        for S in S_rts:
            rhoN = mu2*x*x*S**3 + mu3h; v0 = mp.cbrt(rhoN)
            best = None; bres = mp.mpf("1e99")
            for V in (v0, w1*v0, w1*w1*v0):
                r12 = 1/mp.sqrt((1-A2)*(x*x*S*S+V*V)); r13 = 1/mp.sqrt((1-A3)*(1+V*V)); r23 = 1/mp.sqrt((x*x-y*y)*(1-x*x*S*S))
                for s12 in (1, -1):
                    for s13 in (1, -1):
                        res = abs((y*y*S*(V**3*(s12*r12)**3 - r23**3)*(x**4*S*S - V*V))
                                  - x*(V**3*(s13*r13)**3 - x**3*S**3*r23**3)*(y*y - V*V))
                        if res < bres: bres = res; best = (S, V, s12*r12, s13*r13, r23)
            s_p, v_p, u12_p, u13_p, u23_p = C1.polish_root_c1("XY", bn, (y*best[0], y*best[1], best[2]/y, best[3]/y, best[4]/y), steps=6)
            near.append((s_p/y, v_p/y, y*u12_p, y*u13_p, y*u23_p))
    return near, far
def continue_108_near(x_from, y_from, x_to, y_to, near_from):
    with mp.workdps(80):

        xy_from = [(y_from*S, y_from*V, U12/y_from, U13/y_from, U23/y_from) for (S,V,U12,U13,U23) in near_from]
        bn_to = C1.base_num_c1("XY", x_to, y_to)
        out = []
        for rt in xy_from:
            cur = rt
            for st in (1, 2, 3, 4):
                t = mp.mpf(st) / 4
                xi = x_from + t * (x_to - x_from); yi = y_from + t * (y_to - y_from)
                bn_i = C1.base_num_c1("XY", xi, yi)
                cur = C1.polish_root_c1("XY", bn_i, cur, steps=3)
            cur = C1.polish_root_c1("XY", bn_to, cur, steps=5)
            if abs(C1.eval_ew_num("XY", bn_to, *cur)) > mp.mpf("1e-30"):
                return None
            out.append((cur[0]/y_to, cur[1]/y_to, y_to*cur[2], y_to*cur[3], y_to*cur[4]))
        for i in range(len(out)):
            for j in range(i+1, len(out)):
                if max(abs(out[i][0]-out[j][0]), abs(out[i][1]-out[j][1])) < mp.mpf("1e-15"):
                    return None
        return out
def try_certify_y0_box(args):
    c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(60):
        c1 = mp.mpf(c1_f.numerator)/c1_f.denominator; c2 = mp.mpf(c2_f.numerator)/c2_f.denominator
        r1 = mp.mpf(r1_f.numerator)/r1_f.denominator; r2 = mp.mpf(r2_f.numerator)/r2_f.denominator
        x0_pt = E.pt_of_mpf(c1); y0_pt = E.pt_of_mpf(c2)
        dx = G.fx(r1); dy = G.fx(r2); Dc = (dx, dy, [])
        bn0 = C1.base_num_c1("XY", c1, c2)
        b, bc = eval_base_y0(K, Dc, x0_pt, y0_pt, bn0)
        if b is None: return None, "baseY0", None
        bD = drop_base_y0(Kd, Dc, b)
        if not XY6.check_degen4_xy_v6(Kd, Dc, bD["bm"]): return None, "deg4", None
        dc = XY6.build_degen9_xy_v6(K, Dc, b["bm"], bn0)
        if dc is None: return None, "deg9", None
        near = far = None
        if parent_info is not None:
            near = continue_108_near(parent_info[0], parent_info[1], c1, c2, parent_info[2])
            with mp.workdps(100): far = solve_12_far_exact(c1, c2)
        if near is None:
            near, far = solve_120_y0(c1, c2)
        rp = (c1, c2, near)
        near_cls = []; far_cls = []
        for idx, rt in enumerate(near):
            cc, why = build_y0_class_cert(Kd, Dc, b, bD, True, rt)
            if cc is None: return None, f"near{idx}_{why}", rp
            near_cls.append(cc)
        for idx, rt in enumerate(far):
            cc, why = build_y0_class_cert(Kd, Dc, b, bD, False, rt)
            if cc is None: return None, f"far{idx}_{why}", rp
            far_cls.append(cc)

        for grp, nm in ((near_cls, "ovN"), (far_cls, "ovF")):
            for i in range(len(grp)):
                for j in range(i+1, len(grp)):
                    if not G.cb_nz(to_cb(Dc, tk_sub(grp[i]["_zB"], grp[j]["_zB"]))):
                        if not G.cb_nz(to_cb(Dc, tk_sub(grp[i]["_wB"], grp[j]["_wB"]))):
                            return None, f"{nm}({i},{j})", rp
        maxN = max(G.cb_up(to_cb(Dc, c["_zB"])) for c in near_cls)
        maxF = max(G.cb_up(to_cb(Dc, c["_zB"])) for c in far_cls)
        y2Up = G.cb_up(to_cb(Dc, b["y2"]))
        if maxN * maxF * y2Up >= (ONE ** 3):
            return None, "NFsep", rp
        def strip(c): return {k: v for k, v in c.items() if not k.startswith("_")}
        return dict(c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt, dx=dx, dy=dy,
                    bc=bc, dc=dc, near=[strip(c) for c in near_cls], far=[strip(c) for c in far_cls]), "ok", rp
def fmt_y0_sk(sk):
    tag = sk[0]
    if tag == "imNegSV": return f"(Y0SignKill.imNegSV {E.fmt_tk_c(sk[1])})"
    return f"Y0SignKill.{tag}"
def fmt_y0_bk(bk):
    tag = bk[0]
    if tag == "ewNz": return "Y0BranchKill.ewNz"
    if tag == "imNz": return "Y0BranchKill.imNz"
    return f"(Y0BranchKill.signs {fmt_y0_sk(bk[1])} {fmt_y0_sk(bk[2])})"
def fmt_y0_cls(c):
    return (f"Y0ClassCert.mk {E.fmt_tk_c(c['zC'])} {c['radZ']} {E.fmt_tk_c(c['aInv'])} "
            f"{E.fmt_tk_c(c['wCand'])} {E.fmt_tk_c(c['u12Cand'])} {E.fmt_tk_c(c['u13Cand'])} {E.fmt_tk_c(c['u23Cand'])} "
            f"{fmt_y0_sk(c['killPlus'])} {fmt_y0_sk(c['killMinus'])} "
            f"{fmt_y0_bk(c['o11_pm'])} {fmt_y0_bk(c['o11_mp'])} {fmt_y0_bk(c['o11_mm'])}")
def build_y0_tree(c1_f, c2_f, r1_f, r2_f, Kd, workers, max_rounds=10, init_splits=0):
    root = dict(c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, leaf=None, split=None, children=None, rp=None)
    pending = [root]

    for _ in range(init_splits):
        nxt = []
        for node in pending:
            if node["r1"] >= node["r2"]:
                hr = node["r1"] / 2
                nL = dict(c1=node["c1"]-hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rp=None)
                nR = dict(c1=node["c1"]+hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rp=None)
                node["split"] = "x"; node["children"] = (nL, nR)
            else:
                hr = node["r2"] / 2
                nL = dict(c1=node["c1"], c2=node["c2"]-hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rp=None)
                nR = dict(c1=node["c1"], c2=node["c2"]+hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rp=None)
                node["split"] = "y"; node["children"] = (nL, nR)
            nxt.extend([nL, nR])
        pending = nxt
    t_start = time.time()
    ok_tot = 0
    for rnd in range(max_rounds):
        if not pending: break
        t0 = time.time()
        jobs = [(n["c1"], n["c2"], n["r1"], n["r2"], Kd, n.get("rp")) for n in pending]
        if workers <= 1 or len(jobs) == 1:
            results = [try_certify_y0_box(j) for j in jobs]
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as ex:
                results = list(ex.map(try_certify_y0_box, jobs))
        nxt = []; fails = Counter(); ok_cnt = 0
        for node, (cert, why, rp) in zip(pending, results):
            if cert is not None:
                node["leaf"] = cert; node["rp"] = None; ok_cnt += 1; ok_tot += 1
            else:
                fails[why] += 1
                rp2 = rp if rp is not None else node.get("rp")
                node["rp"] = None
                if node["r1"] >= node["r2"]:
                    hr = node["r1"] / 2
                    nL = dict(c1=node["c1"]-hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rp=rp2)
                    nR = dict(c1=node["c1"]+hr, c2=node["c2"], r1=hr, r2=node["r2"], leaf=None, split=None, children=None, rp=rp2)
                    node["split"] = "x"; node["children"] = (nL, nR)
                else:
                    hr = node["r2"] / 2
                    nL = dict(c1=node["c1"], c2=node["c2"]-hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rp=rp2)
                    nR = dict(c1=node["c1"], c2=node["c2"]+hr, r1=node["r1"], r2=hr, leaf=None, split=None, children=None, rp=rp2)
                    node["split"] = "y"; node["children"] = (nL, nR)
                nxt.extend([nL, nR])
        print(f"[C1-Y0 rnd={rnd}] tried={len(pending)} ok={ok_cnt} (tot={ok_tot}) fail={len(pending)-ok_cnt} fails={dict(fails.most_common(6))} ({time.time()-t0:.1f}s)", flush=True)
        pending = nxt
    if pending:
        raise RuntimeError(f"C1Y0 did not finish in {max_rounds} rounds: {len(pending)} pending")
    print(f"[C1-Y0 TREE OK] leaves={ok_tot} total {time.time()-t_start:.1f}s", flush=True)
    return root
