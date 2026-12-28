"""edition_s.py: the writer of the tiles T1S.  A part of a tile is certified in one of two ways: with 120 separate roots (module boxes), or, near the curve
Delta = A2^2 - mu2 + t^6 mu3 A2^2 = 0, as a strip: 116 separate roots, 4 roots in the coordinate z = (s - s0) / Delta that stay apart when Delta goes to zero,
and a certificate for the curve itself (Lean: TTRGlue1.C1XT.Deg4Box.boxCovered1_of_deg4strip).  Every check of the Lean files is repeated here before a text is written."""
import json, os
from collections import Counter
import boxes
EM = vars(boxes)
mp = EM["mp"]; G = EM["G"]; E = EM["E"]; TK = EM["TK"]; K = EM["K"]; P = EM["P"]; ONE = EM["ONE"]; W1C = EM["W1C"]
to_cb = EM["to_cb_xy"]
eval_rho_xt = EM["eval_rho_xt"]; eval_T12_xt = EM["eval_T12_xt"]; eval_T13_xt = EM["eval_T13_xt"]; eval_T23_xt = EM["eval_T23_xt"]
eval_Ew_xt = EM["eval_Ew_xt"]; eval_N3_xt = EM["eval_N3_xt"]; eval_N5_xt = EM["eval_N5_xt"]
STRIP_DN = mp.mpf("0.02")     # try the strip certificate first when |Delta(centre)| < STRIP_DN

# ------------------------------------------------------------------------------------------------------------------------------
# 1. exact mirrors of TTRGlue1.C1XT.Deg4OpsV1 / Deg4StripOpsV1
# ------------------------------------------------------------------------------------------------------------------------------
def c0(): return TK.tk_cst(P, False, 0)
def mul(Kv, D, a, b): return TK.tk_mul(P, Kv, D, a, b)


def A(i): return ("atom", i)
def NUM(n): return ("num", n)
def ADD(a, b): return ("add", a, b)
def SUB(a, b): return ("sub", a, b)
def MUL(a, b): return ("mul", a, b)
def NEG(a): return ("neg", a)
def SQ(e): return MUL(e, e)
def CB(e): return MUL(e, MUL(e, e))


eX, eT3, eT4, eMA, eS0, eV0, eDD, eZ, eS, eV, eU12, eU13, eU23, eW = [A(i) for i in range(14)]
rSE = SUB(NEG(MUL(SQ(eS0), eV0)), MUL(eMA, ADD(ADD(MUL(NUM(3), MUL(SQ(eS0), eZ)), MUL(NUM(3), MUL(MUL(eS0, eDD), SQ(eZ)))),
                                               MUL(SQ(eDD), CB(eZ)))))
qSE = ADD(ADD(SQ(eV), MUL(eV, eV0)), SQ(eV0))
vwSE = MUL(ADD(eV, eV0), eW)
_f1t = SUB(MUL(MUL(SQ(eX), SQ(eX)), ADD(MUL(NUM(2), MUL(eS0, eZ)), MUL(eDD, SQ(eZ)))), vwSE)
_f2t = NEG(MUL(eT4, vwSE))
_p1 = SUB(MUL(CB(eV), CB(eU12)), MUL(eT3, CB(eU23)))
_p2 = SUB(MUL(CB(eV), CB(eU13)), MUL(MUL(CB(eS), CB(eX)), CB(eU23)))
ewTildeSE = SUB(MUL(MUL(eS, _p1), _f1t), MUL(MUL(MUL(eX, eT3), _p2), _f2t))


def se_tk(Kv, D, vT, qT, e):
    k = e[0]
    if k == "atom":
        return (vT(e[1]), qT(e[1]))
    if k == "num":
        return (TK.tk_cst(P, False, e[1]), TK.tk_cst(P, False, 0))
    if k == "neg":
        av, aq = se_tk(Kv, D, vT, qT, e[1])
        return (TK.tk_neg(av), TK.tk_neg(aq))
    av, aq = se_tk(Kv, D, vT, qT, e[1])
    bv, bq = se_tk(Kv, D, vT, qT, e[2])
    if k == "add":
        return (TK.tk_add(av, bv), TK.tk_add(aq, bq))
    if k == "sub":
        return (TK.tk_sub(av, bv), TK.tk_sub(aq, bq))
    return (mul(Kv, D, av, bv), TK.tk_add(mul(Kv, D, aq, bv), mul(Kv, D, av, bq)))


def atom_fn(lst):
    return lambda i: lst[i] if i < len(lst) else TK.tk_cst(P, False, 0)


ZERO_FN = lambda i: TK.tk_cst(P, False, 0)


def eval_s0v0d(Kv, D, bm):
    s0 = TK.tk_inv(P, Kv, D, mul(Kv, D, bm["A2"], bm["t2"]))
    it2 = TK.tk_inv(P, Kv, D, bm["t2"])
    if s0 is None or it2 is None:
        return None
    A2_2 = G.tk_sq(Kv, D, bm["A2"])
    dl = TK.tk_add(TK.tk_sub(A2_2, bm["mu2"]), mul(Kv, D, mul(Kv, D, G.tk_sq(Kv, D, bm["t3"]), bm["mu3h"]), A2_2))
    return (s0, TK.tk_neg(it2), dl)


def atom_vals(Kv, D, bm, s0, v0, dl, z, s, v, u12, u13h, u23h, w):
    return [bm["x"], bm["t3"], bm["t4"], mul(Kv, D, bm["mu2"], bm["A2"]), s0, v0, dl, z, s, v, u12, u13h, u23h, w]


def w_val(Kv, D, vals):
    iQ = TK.tk_inv(P, Kv, D, se_tk(Kv, D, atom_fn(vals), ZERO_FN, qSE)[0])
    if iQ is None:
        return None
    return mul(Kv, D, se_tk(Kv, D, atom_fn(vals), ZERO_FN, rSE)[0], iQ)


def ewtilde_val(Kv, D, bm, s0, v0, dl, z, s, v, u12, u13h, u23h):
    pre = atom_vals(Kv, D, bm, s0, v0, dl, z, s, v, u12, u13h, u23h, c0())
    w = w_val(Kv, D, pre)
    if w is None:
        return None
    return se_tk(Kv, D, atom_fn(atom_vals(Kv, D, bm, s0, v0, dl, z, s, v, u12, u13h, u23h, w)), ZERO_FN, ewTildeSE)[0]


def kit_slopes_xt(Kd, D, bm, s, v, u12, u13h, u23h):
    c1 = TK.tk_cst(P, False, 1); c2 = TK.tk_cst(P, False, 2); c3 = TK.tk_cst(P, False, 3)
    s2 = G.tk_sq(Kd, D, s); v2 = G.tk_sq(Kd, D, v)
    u12_2 = G.tk_sq(Kd, D, u12); u13_2 = G.tk_sq(Kd, D, u13h); u23_2 = G.tk_sq(Kd, D, u23h)
    inv3v2 = TK.tk_inv(P, Kd, D, mul(Kd, D, c3, v2))
    if inv3v2 is None:
        return None
    qv3 = TK.tk_neg(mul(Kd, D, mul(Kd, D, c3, mul(Kd, D, bm["mu2"], bm["A2"])), s2))
    qv = mul(Kd, D, qv3, inv3v2)
    qT12 = TK.tk_neg(mul(Kd, D, TK.tk_sub(c1, bm["A2"]),
                         TK.tk_sub(mul(Kd, D, bm["A2"], mul(Kd, D, c2, s)), mul(Kd, D, mul(Kd, D, c2, v), qv))))
    qT13 = mul(Kd, D, mul(Kd, D, TK.tk_add(c1, bm["t2"]), bm["t2"]), mul(Kd, D, mul(Kd, D, c2, v), qv))
    A2t2 = mul(Kd, D, bm["A2"], bm["t2"])
    qT23 = TK.tk_neg(mul(Kd, D, mul(Kd, D, TK.tk_add(c1, A2t2), A2t2), mul(Kd, D, c2, s)))
    i12 = TK.tk_inv(P, Kd, D, mul(Kd, D, c2, u12))
    i13 = TK.tk_inv(P, Kd, D, mul(Kd, D, c2, u13h))
    i23 = TK.tk_inv(P, Kd, D, mul(Kd, D, c2, u23h))
    if i12 is None or i13 is None or i23 is None:
        return None
    qu12 = TK.tk_neg(mul(Kd, D, mul(Kd, D, G.tk_sq(Kd, D, u12_2), i12), qT12))
    qu13 = TK.tk_neg(mul(Kd, D, mul(Kd, D, G.tk_sq(Kd, D, u13_2), i13), qT13))
    qu23 = TK.tk_neg(mul(Kd, D, mul(Kd, D, G.tk_sq(Kd, D, u23_2), i23), qT23))
    return (qv, qu12, qu13, qu23)


def ewtilde_slope(Kd, D, bmD, s0, v0, dl, z, s, v, u12, u13h, u23h):
    zero = c0(); one = TK.tk_cst(P, False, 1)
    ks = kit_slopes_xt(Kd, D, bmD, s, v, u12, u13h, u23h)
    if ks is None:
        return None
    qv, qu12, qu13, qu23 = ks
    qvz = mul(Kd, D, dl, qv)
    pre = atom_vals(Kd, D, bmD, s0, v0, dl, z, s, v, u12, u13h, u23h, zero)
    qpre = [zero] * 7 + [one, dl, qvz, mul(Kd, D, dl, qu12), mul(Kd, D, dl, qu13), mul(Kd, D, dl, qu23), zero]
    RQ = se_tk(Kd, D, atom_fn(pre), atom_fn(qpre), rSE)
    QQ = se_tk(Kd, D, atom_fn(pre), atom_fn(qpre), qSE)
    iQ = TK.tk_inv(P, Kd, D, QQ[0])
    if iQ is None:
        return None
    w = mul(Kd, D, RQ[0], iQ)
    qw = mul(Kd, D, TK.tk_sub(RQ[1], mul(Kd, D, w, QQ[1])), iQ)
    vals = atom_vals(Kd, D, bmD, s0, v0, dl, z, s, v, u12, u13h, u23h, w)
    qs = [zero] * 7 + [one, dl, qvz, mul(Kd, D, dl, qu12), mul(Kd, D, dl, qu13), mul(Kd, D, dl, qu23), qw]
    return se_tk(Kd, D, atom_fn(vals), atom_fn(qs), ewTildeSE)[1]


def check_other_branches_xt(Kd, D, bmD, omgT, omg2T, s, v, u23h, o11):
    def chk(vv, uu12, uu13):
        if G.cb_nz(to_cb(P, D, eval_Ew_xt(Kd, D, bmD, s, vv, uu12, uu13, u23h))):
            return True
        return G.cb_imNz(to_cb(P, D, mul(Kd, D, eval_N5_xt(Kd, D, bmD, s, vv, uu12, uu13, u23h), G.tk_conj(eval_N3_xt(Kd, D, bmD, s, vv)))))
    for vm, k12, k13 in ((mul(Kd, D, omgT, v), "u12_m1", "u13_m1"), (mul(Kd, D, omg2T, v), "u12_m2", "u13_m2")):
        a12 = G.cert_rsqrt(Kd, D, eval_T12_xt(Kd, D, bmD, s, vm), o11[k12])
        a13 = G.cert_rsqrt(Kd, D, eval_T13_xt(Kd, D, bmD, vm), o11[k13])
        if a12 is None or a13 is None:
            return False
        n12 = TK.tk_neg(a12); n13 = TK.tk_neg(a13)
        if not (chk(vm, a12, a13) and chk(vm, a12, n13) and chk(vm, n12, a13) and chk(vm, n12, n13)):
            return False
    return True


def check_sign_kill_xt(Kd, D, bmD, realOK, s, v, u12, u13h, u23h, n5n3c, k):
    """mirror of the kit's checkC1XTSignKill; k3_j5xt is not mirrored here (returns None = unknown)"""
    tag = k[0]
    if tag == "imNegSV":
        iv = G.cert_inv(Kd, D, v, k[1])
        return iv is not None and EM["cb_im_neg"](to_cb(P, D, mul(Kd, D, s, iv)))
    if tag == "realUnique":
        return bool(realOK) and G.cb_nz(to_cb(P, D, EM["eval_SpotNum_xt"](Kd, D, bmD, s, v, u12, u13h, u23h)))
    if tag == "k2_e3dRed":
        return G.cb_notNonnegReal(to_cb(P, D, EM["eval_E3dRed_xt"](Kd, D, bmD, s, v, u12, u13h, u23h)))
    if tag == "imNzN5N3":
        return G.cb_imNz(to_cb(P, D, n5n3c))
    if tag == "reNegN5N3":
        return G.cb_reNeg(to_cb(P, D, n5n3c))
    if tag == "k4_holder":
        return G.cb_reNeg(to_cb(P, D, EM["eval_PolyHolder_xt"](Kd, D, bmD, s, v, u12, u13h, u23h)))
    return None


def pick_kill_xt(Kd, D, bmD, realOK, s, v, u12, u13h, u23h, n53s):
    """the tests of pick_kill in the order of module boxes, the sign of the imaginary part first"""
    iv_c = G.make_inv_cand(Kd, D, v)
    iv = G.cert_inv(Kd, D, v, iv_c)
    if iv is not None and EM["cb_im_neg"](to_cb(P, D, mul(Kd, D, s, iv))):
        return ("imNegSV", iv_c)
    if realOK:
        spot = EM["eval_SpotNum_xt"](Kd, D, bmD, s, v, u12, u13h, u23h)
        if G.cb_nz(to_cb(P, D, spot)):
            return ("realUnique",)
    if G.cb_imNz(to_cb(P, D, n53s)): return ("imNzN5N3",)
    if G.cb_reNeg(to_cb(P, D, n53s)): return ("reNegN5N3",)
    if G.cb_notNonnegReal(to_cb(P, D, EM["eval_E3dRed_xt"](Kd, D, bmD, s, v, u12, u13h, u23h))): return ("k2_e3dRed",)
    if G.cb_reNeg(to_cb(P, D, EM["eval_PolyHolder_xt"](Kd, D, bmD, s, v, u12, u13h, u23h))): return ("k4_holder",)
    return None


def check_deg4_blow(Kd, D, bm, bmD, omgT, omg2T, s0T, v0T, dT, s0D, v0D, dD, cc):
    """exact mirror of Deg4Ops.checkDeg4Blow; returns (ok, why)"""
    zC = cc["zC"]
    if not (zC[1] == [] and zC[2] == 0 and 0 < cc["radZ"]):
        return False, "zshape"
    zBox = TK.tk_ballAt(zC, cc["radZ"])
    sC = TK.tk_add(s0T, mul(K, D, dT, zC))
    sB = TK.tk_add(s0T, mul(K, D, dT, zBox))
    vC = G.cert_cbrt(K, D, eval_rho_xt(K, D, bm, sC), cc["vCand"])
    vB = G.cert_cbrt(K, D, eval_rho_xt(K, D, bm, sB), cc["vCand"])
    if vC is None or vB is None:
        return False, "vC"
    us = (G.cert_rsqrt(K, D, eval_T12_xt(K, D, bm, sC, vC), cc["u12Cand"]),
          G.cert_rsqrt(K, D, eval_T13_xt(K, D, bm, vC), cc["u13hCand"]),
          G.cert_rsqrt(K, D, eval_T23_xt(K, D, bm, sC), cc["u23hCand"]),
          G.cert_rsqrt(K, D, eval_T12_xt(K, D, bm, sB, vB), cc["u12Cand"]),
          G.cert_rsqrt(K, D, eval_T13_xt(K, D, bm, vB), cc["u13hCand"]),
          G.cert_rsqrt(K, D, eval_T23_xt(K, D, bm, sB), cc["u23hCand"]))
    if any(u is None for u in us):
        return False, "uC"
    u12C, u13C, u23C, u12B, u13B, u23B = us
    zD = G.drop_order(Kd, D, zBox); sD = G.drop_order(Kd, D, sB); vD = G.drop_order(Kd, D, vB)
    u12D = G.drop_order(Kd, D, u12B); u13D = G.drop_order(Kd, D, u13B); u23D = G.drop_order(Kd, D, u23B)
    aInvD = G.drop_order(Kd, D, cc["aInv"])
    ewtC = ewtilde_val(K, D, bm, s0T, v0T, dT, zC, sC, vC, u12C, u13C, u23C)
    dEwt = ewtilde_slope(Kd, D, bmD, s0D, v0D, dD, zD, sD, vD, u12D, u13D, u23D)
    m01 = ewtilde_val(Kd, D, bmD, s0D, v0D, dD, zD, sD, vD, u12D, TK.tk_neg(u13D), u23D)
    m10 = ewtilde_val(Kd, D, bmD, s0D, v0D, dD, zD, sD, vD, TK.tk_neg(u12D), u13D, u23D)
    m11 = ewtilde_val(Kd, D, bmD, s0D, v0D, dD, zD, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), u23D)
    if ewtC is None or dEwt is None or m01 is None or m10 is None or m11 is None:
        return False, "ewtNone"
    one = TK.tk_cst(P, False, 1)
    aEw = G.cb_up(TK.tk_toCB(P, D, mul(K, D, cc["aInv"], ewtC)))
    kLip = G.cb_up(TK.tk_toCB(P, D, TK.tk_sub(one, mul(Kd, D, aInvD, dEwt))))
    if not (kLip < ONE and aEw + G.cdivP(P, kLip * cc["radZ"]) <= cc["radZ"]):
        return False, "kraw"
    if not (G.cb_nz(to_cb(P, D, sD)) and G.cb_nz(to_cb(P, D, vD))):
        return False, "okNz"
    if not (G.cb_nz(to_cb(P, D, m01)) and G.cb_nz(to_cb(P, D, m10)) and G.cb_nz(to_cb(P, D, m11))):
        return False, "okM0"
    if not check_other_branches_xt(Kd, D, bmD, omgT, omg2T, sD, vD, u23D, cc["o11"]):
        return False, "okBr"
    n5n3c = mul(Kd, D, eval_N5_xt(Kd, D, bmD, sD, vD, u12D, u13D, u23D), G.tk_conj(eval_N3_xt(Kd, D, bmD, sD, vD)))
    tar = EM["tk_all_real"]
    realOK = tar(zC) and tar(cc["vCand"]) and tar(cc["u12Cand"]) and tar(cc["u13hCand"]) and tar(cc["u23hCand"])
    kp = check_sign_kill_xt(Kd, D, bmD, realOK, sD, vD, u12D, u13D, u23D, n5n3c, cc["killPlus"])
    km = check_sign_kill_xt(Kd, D, bmD, realOK, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), TK.tk_neg(u23D), TK.tk_neg(n5n3c), cc["killMinus"])
    if not kp or not km:
        return False, "kill(%s,%s)" % (kp, km)
    return True, "ok"


def check_degen4_three_xt(Kd, D, bmD):
    A2_2 = G.tk_sq(Kd, D, bmD["A2"]); t6 = G.tk_sq(Kd, D, bmD["t3"])
    t3 = mul(Kd, D, mul(Kd, D, t6, bmD["mu3h"]), A2_2)
    return (G.cb_nz(to_cb(P, D, TK.tk_add(TK.tk_add(A2_2, bmD["mu2"]), t3))) and
            G.cb_nz(to_cb(P, D, TK.tk_sub(TK.tk_add(A2_2, bmD["mu2"]), t3))) and
            G.cb_nz(to_cb(P, D, TK.tk_sub(TK.tk_sub(A2_2, bmD["mu2"]), t3))))


STRAT_KEYS = ("kPPP", "kPPN", "kPNP", "kPNN", "kNPP", "kNPN", "kNNP", "kNNN")


def strat_patterns(a, b, c):
    na, nb, nc = TK.tk_neg(a), TK.tk_neg(b), TK.tk_neg(c)
    return ((a, b, c), (a, b, nc), (a, nb, c), (a, nb, nc), (na, b, c), (na, b, nc), (na, nb, c), (na, nb, nc))


def check_stratum_xt(Kd, D, bmD, omgT, omg2T, s0D, v0D, sc):
    a = G.cert_rsqrt(Kd, D, eval_T12_xt(Kd, D, bmD, s0D, v0D), sc["u12Cand"])
    b = G.cert_rsqrt(Kd, D, eval_T13_xt(Kd, D, bmD, v0D), sc["u13hCand"])
    c = G.cert_rsqrt(Kd, D, eval_T23_xt(Kd, D, bmD, s0D), sc["u23hCand"])
    if a is None or b is None or c is None:
        return False, "stratRsqrt"
    tar = EM["tk_all_real"]
    realOK = tar(sc["u12Cand"]) and tar(sc["u13hCand"]) and tar(sc["u23hCand"])
    n3c = G.tk_conj(eval_N3_xt(Kd, D, bmD, s0D, v0D))
    for key, (aa, bb, cc_) in zip(STRAT_KEYS, strat_patterns(a, b, c)):
        n53 = mul(Kd, D, eval_N5_xt(Kd, D, bmD, s0D, v0D, aa, bb, cc_), n3c)
        if not check_sign_kill_xt(Kd, D, bmD, realOK, s0D, v0D, aa, bb, cc_, n53, sc[key]):
            return False, "stratKill_" + key
    if not check_other_branches_xt(Kd, D, bmD, omgT, omg2T, s0D, v0D, c, sc["o11"]):
        return False, "stratBr"
    return True, "ok"


def blow_sball(D, s0T, dT, cb):
    return TK.tk_add(s0T, mul(K, D, dT, TK.tk_ballAt(cb["zC"], cb["radZ"])))


def check_blow_zdisj(D, blows):
    for i in range(len(blows)):
        for j in range(i + 1, len(blows)):
            zi = TK.tk_ballAt(blows[i]["zC"], blows[i]["radZ"]); zj = TK.tk_ballAt(blows[j]["zC"], blows[j]["radZ"])
            if not G.cb_nz(to_cb(P, D, TK.tk_sub(zi, zj))):
                return False
    return True


def check_guards(D, s0T, dT, normals, blows):
    sbs = [blow_sball(D, s0T, dT, cb) for cb in blows]
    for cn in normals:
        sball = TK.tk_ballAt(cn["sC"], cn["radS"])
        if not G.cb_nz(to_cb(P, D, TK.tk_sub(sball, s0T))):
            return False
        for sb in sbs:
            if not G.cb_nz(to_cb(P, D, TK.tk_sub(sball, sb))):
                return False
    return True


def check_pairwise_sv(D, normals):
    """the same calculation as checkC1XTPairwiseSVDisj in Lean (s-balls, then v-balls)"""
    for i in range(len(normals)):
        b1 = normals[i]["_sBox"]; v1 = normals[i]["_vB"]
        for j in range(i + 1, len(normals)):
            if not G.cb_nz(to_cb(P, D, TK.tk_sub(b1, normals[j]["_sBox"]))):
                if not G.cb_nz(to_cb(P, D, TK.tk_sub(v1, normals[j]["_vB"]))):
                    return False, (i, j)
    return True, None

# ------------------------------------------------------------------------------------------------------------------------------
# 2. numerics of the blow-up chart
# ------------------------------------------------------------------------------------------------------------------------------
def num_base(x, t):
    A2 = -x * x; t2 = t * t; t3 = t2 * t
    den = 1 - x ** 3 * t3
    mu2 = -x * (1 + t3) / den; mu3h = (1 + x ** 3) / den
    s0 = 1 / (A2 * t2); v0 = -1 / t2
    Dl = A2 * A2 - mu2 + t3 * t3 * mu3h * A2 * A2
    return dict(x=x, t=t, A2=A2, t2=t2, t3=t3, t4=t2 * t2, mu2=mu2, mu3h=mu3h, s0=s0, v0=v0, D=Dl)


def num_blow_tuple(nb, z, sig):
    """(EwTilde, (s, v, u12, u13h, u23h)) at z for the sign pattern sig (branch of v nearest v0)"""
    x, t, A2, t2, t3, t4, mu2, mu3h, s0, v0, Dl = (nb[k] for k in ("x", "t", "A2", "t2", "t3", "t4", "mu2", "mu3h", "s0", "v0", "D"))
    s = s0 + Dl * z
    rho = mu3h - mu2 * A2 * s ** 3
    vb = mp.cbrt(rho)
    v = min((vb, W1C * vb, W1C * W1C * vb), key=lambda q: abs(q - v0))
    R = -s0 * s0 * v0 - mu2 * A2 * (3 * s0 * s0 * z + 3 * s0 * Dl * z * z + Dl * Dl * z ** 3)
    w = R / (v * v + v * v0 + v0 * v0)
    T12 = -(1 - A2) * (A2 * s * s - v * v); T13 = (1 + t2) * (1 + t2 * v * v); T23 = -(1 + A2 * t2) * (1 + A2 * t2 * s * s)
    u12 = sig[0] / mp.sqrt(T12); u13 = sig[1] / mp.sqrt(T13); u23 = sig[2] / mp.sqrt(T23)
    F1t = x ** 4 * (2 * s0 * z + Dl * z * z) - (v + v0) * w
    F2t = -t4 * (v + v0) * w
    P1 = v ** 3 * u12 ** 3 - t3 * u23 ** 3
    P2 = v ** 3 * u13 ** 3 - s ** 3 * x ** 3 * u23 ** 3
    return s * P1 * F1t - x * t3 * P2 * F2t, (s, v, u12, u13, u23)


def polish_z(nb, z, sig, steps=40):
    h = mp.mpf("1e-20")
    for _ in range(steps):
        f, _ = num_blow_tuple(nb, z, sig)
        fp, _ = num_blow_tuple(nb, z + h, sig)
        fm, _ = num_blow_tuple(nb, z - h, sig)
        d = (fp - fm) / (2 * h)
        if d == 0:
            break
        dz = f / d
        z = z - dz
        if abs(dz) < mp.mpf("1e-32") * (1 + abs(z)):
            break
    return z


def sign_of(u, T):
    r = 1 / mp.sqrt(T)
    return 1 if abs(u - r) <= abs(u + r) else -1


def find_cluster(nb, rts):
    """the 4 roots nearest to (s0, v0): indices, z's, sign patterns; None if there is no clean gap"""
    d = sorted(((abs(r[0] - nb["s0"]) + abs(r[1] - nb["v0"]), i) for i, r in enumerate(rts)))
    if not (d[3][0] < mp.mpf("0.1") * d[4][0]):
        return None
    out = []
    for _, i in d[:4]:
        s, v, u12, u13, u23 = rts[i]
        A2, t2 = nb["A2"], nb["t2"]
        T12 = -(1 - A2) * (A2 * s * s - v * v); T13 = (1 + t2) * (1 + t2 * v * v); T23 = -(1 + A2 * t2) * (1 + A2 * t2 * s * s)
        sig = (sign_of(u12, T12), sign_of(u13, T13), sign_of(u23, T23))
        z = (s - nb["s0"]) / nb["D"] if nb["D"] != 0 else mp.mpf(0)
        out.append((i, polish_z(nb, z, sig), sig))
    return out


def fit_z_c1(c1, c2, r1, r2, z0, sig):
    """Chebyshev Taylor fit of z(X, Y) on the box (same layout as fit_sC_c1 in module boxes), continuation in z"""
    GRID_F = EM["GRID_F"]; PINV_F = EM["PINV_F"]
    n = len(GRID_F)
    per = [None] * n
    per[0] = z0
    for gi in range(1, n):
        gu, gv = GRID_F[gi]
        jn = min(range(gi), key=lambda j: (GRID_F[j][0] - gu) ** 2 + (GRID_F[j][1] - gv) ** 2)
        nb = num_base(c1 + gu * r1, c2 + gv * r2)
        per[gi] = polish_z(nb, per[jn], sig)
    co = []
    idx = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1):
            i = d - j
            if d == 0:
                row.append(E.pt_of_mpc(z0))
            else:
                cv = sum(mp.mpf(PINV_F[idx][k]) * per[k] for k in range(n)) / ((r1 ** i) * (r2 ** j))
                row.append(E.pt_of_mpc(mp.mpc(cv)))
            idx += 1
        co.append(row)
    return (co, [], 0)

# ------------------------------------------------------------------------------------------------------------------------------
# 3. builders
# ------------------------------------------------------------------------------------------------------------------------------
def build_o11(Kd, D, bmD, sD, vD, s_n, v_n, A2n, tn):
    oc = {}
    for m in (1, 2):
        om = G.tk_omg() if m == 1 else G.tk_omg2()
        vm = mul(Kd, D, om, vD)
        vm_n = (W1C if m == 1 else W1C * W1C) * v_n
        t12n = -(1 - A2n) * (A2n * s_n ** 2 - vm_n ** 2)
        t13n = (1 + tn ** 2) * (1 + tn ** 2 * vm_n ** 2)
        oc["u12_m%d" % m] = G.make_rsqrt_cand(Kd, eval_T12_xt(Kd, D, bmD, sD, vm), 1 / mp.sqrt(t12n))
        oc["u13_m%d" % m] = G.make_rsqrt_cand(Kd, eval_T13_xt(Kd, D, bmD, vm), 1 / mp.sqrt(t13n))
    return oc


def build_deg4_blow_cert(Kd, D, bm, bmD, c1, c2, r1, r2, z0, sig, S):
    s0T, v0T, dT, s0D, v0D, dD = S
    tre = EM["tk_re_only"]
    nb = num_base(c1, c2)
    _, (s_n, v_n, u12_n, u13_n, u23_n) = num_blow_tuple(nb, z0, sig)
    is_real = abs(mp.im(z0)) < mp.mpf("1e-20")
    zC = fit_z_c1(c1, c2, r1, r2, z0, sig)
    if is_real:
        zC = tre(zC)
    sC = TK.tk_add(s0T, mul(K, D, dT, zC))
    vCand = G.make_cbrt_cand(K, eval_rho_xt(K, D, bm, sC), v_n)
    if is_real: vCand = tre(vCand)
    vC = G.cert_cbrt(K, D, eval_rho_xt(K, D, bm, sC), vCand)
    if vC is None: return None, "b_vC"
    u12Cand = G.make_rsqrt_cand(K, eval_T12_xt(K, D, bm, sC, vC), u12_n)
    u13Cand = G.make_rsqrt_cand(K, eval_T13_xt(K, D, bm, vC), u13_n)
    u23Cand = G.make_rsqrt_cand(K, eval_T23_xt(K, D, bm, sC), u23_n)
    if is_real:
        u12Cand = tre(u12Cand); u13Cand = tre(u13Cand); u23Cand = tre(u23Cand)
    u12C = G.cert_rsqrt(K, D, eval_T12_xt(K, D, bm, sC, vC), u12Cand)
    u13C = G.cert_rsqrt(K, D, eval_T13_xt(K, D, bm, vC), u13Cand)
    u23C = G.cert_rsqrt(K, D, eval_T23_xt(K, D, bm, sC), u23Cand)
    if u12C is None or u13C is None or u23C is None: return None, "b_uC"
    ewtC = ewtilde_val(K, D, bm, s0T, v0T, dT, zC, sC, vC, u12C, u13C, u23C)
    dEw_c = ewtilde_slope(K, D, bm, s0T, v0T, dT, zC, sC, vC, u12C, u13C, u23C)
    if ewtC is None or dEw_c is None: return None, "b_dEw_c"
    aInv_full = G.make_inv_cand(K, D, dEw_c)
    aInv = (aInv_full[0][:Kd + 1], [], 0)
    aEw_tr = G.cb_up(TK.tk_toCB(P, D, mul(K, D, aInv, ewtC)))
    aEw_fl = G.cb_up(TK.tk_toCB(P, D, mul(K, D, aInv_full, ewtC)))
    if aEw_tr > 2 * aEw_fl + 1000:
        aInv = aInv_full; aEw = aEw_fl
    else:
        aEw = aEw_tr
    cc = dict(zC=zC, radZ=0, aInv=aInv, vCand=vCand, u12Cand=u12Cand, u13hCand=u13Cand, u23hCand=u23Cand)
    omgT, omg2T = G.tk_omg(), G.tk_omg2()
    last = "b_kraw"
    for mult in (2, 4, 8, 20, 60):
        radZ = max(aEw * mult + 100, G.fx(mp.mpf("1e-28")))
        zBox = TK.tk_ballAt(zC, radZ)
        sB = TK.tk_add(s0T, mul(K, D, dT, zBox))
        vB = G.cert_cbrt(K, D, eval_rho_xt(K, D, bm, sB), vCand)
        if vB is None: continue
        uB = (G.cert_rsqrt(K, D, eval_T12_xt(K, D, bm, sB, vB), u12Cand), G.cert_rsqrt(K, D, eval_T13_xt(K, D, bm, vB), u13Cand),
              G.cert_rsqrt(K, D, eval_T23_xt(K, D, bm, sB), u23Cand))
        if any(u is None for u in uB): continue
        sD = G.drop_order(Kd, D, sB); vD = G.drop_order(Kd, D, vB)
        u12D, u13D, u23D = (G.drop_order(Kd, D, u) for u in uB)
        cc["radZ"] = radZ
        cc["o11"] = build_o11(Kd, D, bmD, sD, vD, s_n, v_n, nb["A2"], nb["t"])
        n53 = mul(Kd, D, eval_N5_xt(Kd, D, bmD, sD, vD, u12D, u13D, u23D), G.tk_conj(eval_N3_xt(Kd, D, bmD, sD, vD)))
        tar = EM["tk_all_real"]
        realOK = tar(zC) and tar(vCand) and tar(u12Cand) and tar(u13Cand) and tar(u23Cand)
        kp = pick_kill_xt(Kd, D, bmD, realOK, sD, vD, u12D, u13D, u23D, n53)
        kn = pick_kill_xt(Kd, D, bmD, realOK, sD, vD, TK.tk_neg(u12D), TK.tk_neg(u13D), TK.tk_neg(u23D), TK.tk_neg(n53))
        if kp is None or kn is None:
            last = "b_kill(%s,%s)" % (kp, kn); continue
        cc["killPlus"] = kp; cc["killMinus"] = kn
        ok, why = check_deg4_blow(Kd, D, bm, bmD, omgT, omg2T, s0T, v0T, dT, s0D, v0D, dD, cc)
        if ok:
            return cc, "ok"
        last = "b_" + why
    return None, last


def build_stratum_cert(Kd, D, bmD, s0D, v0D, nb):
    s0n, v0n, A2n, tn = nb["s0"], nb["v0"], nb["A2"], nb["t"]
    t2 = tn * tn
    T12n = -(1 - A2n) * (A2n * s0n ** 2 - v0n ** 2); T13n = (1 + t2) * (1 + t2 * v0n ** 2); T23n = -(1 + A2n * t2) * (1 + A2n * t2 * s0n ** 2)
    tre = EM["tk_re_only"]
    sc = dict(u12Cand=tre(G.make_rsqrt_cand(Kd, eval_T12_xt(Kd, D, bmD, s0D, v0D), 1 / mp.sqrt(T12n))),
              u13hCand=tre(G.make_rsqrt_cand(Kd, eval_T13_xt(Kd, D, bmD, v0D), 1 / mp.sqrt(T13n))),
              u23hCand=tre(G.make_rsqrt_cand(Kd, eval_T23_xt(Kd, D, bmD, s0D), 1 / mp.sqrt(T23n))))
    a = G.cert_rsqrt(Kd, D, eval_T12_xt(Kd, D, bmD, s0D, v0D), sc["u12Cand"])
    b = G.cert_rsqrt(Kd, D, eval_T13_xt(Kd, D, bmD, v0D), sc["u13hCand"])
    c = G.cert_rsqrt(Kd, D, eval_T23_xt(Kd, D, bmD, s0D), sc["u23hCand"])
    if a is None or b is None or c is None:
        return None, "s_rsqrt"
    n3c = G.tk_conj(eval_N3_xt(Kd, D, bmD, s0D, v0D))
    for key, (aa, bb, cc_) in zip(STRAT_KEYS, strat_patterns(a, b, c)):
        n53 = mul(Kd, D, eval_N5_xt(Kd, D, bmD, s0D, v0D, aa, bb, cc_), n3c)
        k = pick_kill_xt(Kd, D, bmD, True, s0D, v0D, aa, bb, cc_, n53)
        if k is None:
            return None, "s_kill_" + key
        sc[key] = k
    sc["o11"] = build_o11(Kd, D, bmD, s0D, v0D, s0n, v0n, A2n, tn)
    ok, why = check_stratum_xt(Kd, D, bmD, G.tk_omg(), G.tk_omg2(), s0D, v0D, sc)
    if not ok:
        return None, "s_" + why
    return sc, "ok"


def try_certify_strip_box(args):
    """(chart, c1, c2, r1, r2, Kd, parent_info) -> (leaf or None, why, rts_pack); leaf['kind'] = 'strip'"""
    chart, c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(60):
        c1 = mp.mpf(c1_f.numerator) / c1_f.denominator; c2 = mp.mpf(c2_f.numerator) / c2_f.denominator
        r1 = mp.mpf(r1_f.numerator) / r1_f.denominator; r2 = mp.mpf(r2_f.numerator) / r2_f.denominator
        x0_pt = E.pt_of_mpf(c1); y0_pt = E.pt_of_mpf(c2)
        dx = G.fx(r1); dy = G.fx(r2); D = (dx, dy, [])
        bn0 = EM["base_num_c1"]("XT", c1, c2)
        bm, bc = EM["eval_base_c1xt"](K, D, x0_pt, y0_pt, bn0)
        if bm is None: return None, "s_baseXT", None
        bmD = EM["drop_base_c1xt"](Kd, D, bm)
        if not G.cb_nz(to_cb(P, D, TK.tk_sub(G.tk_pow4(Kd, D, bmD["A2"]), G.tk_sq(Kd, D, bmD["mu2"])))):
            return None, "s_okTop", None
        if not check_degen4_three_xt(Kd, D, bmD): return None, "s_degen4three", None
        dc = EM["build_degen9_xt"](Kd, D, bmD, bn0)
        if dc is None: return None, "s_degen9", None
        S1 = eval_s0v0d(K, D, bm); S2 = eval_s0v0d(Kd, D, bmD)
        if S1 is None or S2 is None: return None, "s_s0v0d", None
        S = (S1[0], S1[1], S1[2], S2[0], S2[1], S2[2])
        bf_grid = [EM["_base_f_c1"]("XT", float(c1) + gx * float(r1), float(c2) + gy * float(r2)) for (gx, gy) in EM["GRID_F"]]
        rts = None
        if parent_info is not None:
            pc1, pc2, prts = parent_info
            rts = EM["continue_120_roots_c1"]("XT", pc1, pc2, c1, c2, prts)
        if rts is None:
            rts = EM["find_all_120_roots_c1"]("XT", c1, c2)
        rts_pack = (c1, c2, rts)
        nb = num_base(c1, c2)
        cl = find_cluster(nb, rts)
        if cl is None: return None, "s_nocluster", rts_pack
        cidx = set(i for i, _, _ in cl)
        normals = []
        for idx, rt in enumerate(rts):
            if idx in cidx: continue
            cc, why = EM["build_c1_class_cert"]("XT", Kd, D, bm, bmD, c1, c2, r1, r2, rt, bn0, bf_grid)
            if cc is None: return None, "s_cls%d_%s" % (idx, why), rts_pack
            normals.append(cc)
        ok, pr = check_pairwise_sv(D, normals)
        if not ok: return None, "s_svDisj%s" % (pr,), rts_pack
        blows = []
        for (i, z0, sig) in sorted(cl, key=lambda q: mp.re(q[1])):
            cb, why = build_deg4_blow_cert(Kd, D, bm, bmD, c1, c2, r1, r2, z0, sig, S)
            if cb is None: return None, "s_blow%d_%s" % (len(blows), why), rts_pack
            blows.append(cb)
        if not check_blow_zdisj(D, blows): return None, "s_zdisj", rts_pack
        if not check_guards(D, S1[0], S1[2], normals, blows): return None, "s_guard", rts_pack
        sc, why = build_stratum_cert(Kd, D, bmD, S2[0], S2[1], nb)
        if sc is None: return None, why, rts_pack
        for c in normals:
            c.pop("_vB", None); c.pop("_sBox", None)
        return dict(kind="strip", chart="XT", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0_pt, y0_pt=y0_pt, dx=dx, dy=dy,
                    bc=bc, dc=dc, normals=normals, blows=blows, sc=sc), "ok", rts_pack


def try_certify_mixed_box(args):
    chart, c1_f, c2_f, r1_f, r2_f, Kd, parent_info = args
    with mp.workdps(30):
        nb = num_base(mp.mpf(c1_f.numerator) / c1_f.denominator, mp.mpf(c2_f.numerator) / c2_f.denominator)
        near = abs(nb["D"]) < STRIP_DN
    order = (try_certify_strip_box, EM["try_certify_c1_box"]) if near else (EM["try_certify_c1_box"], try_certify_strip_box)
    why_all = []
    rp_keep = None
    for fn in order:
        cert, why, rp = fn(args)
        if cert is not None:
            if "kind" not in cert:
                cert["kind"] = "normal"
            return cert, why, rp
        why_all.append(why)
        if rp is not None:
            rp_keep = rp
            args = (chart, c1_f, c2_f, r1_f, r2_f, Kd, (rp[0], rp[1], rp[2]))
    return None, "|".join(why_all), rp_keep


# ------------------------------------------------------------------------------------------------------------------------------
# 4. Lean writer (parts with 120 separate roots and strips)
# ------------------------------------------------------------------------------------------------------------------------------
def fmt_o11(oc):
    f = E.fmt_tk_c
    return "(Other11Cert.mk %s %s %s %s)" % (f(oc["u12_m1"]), f(oc["u13_m1"]), f(oc["u12_m2"]), f(oc["u13_m2"]))


def fmt_blow(cb):
    f = E.fmt_tk_c; sk = EM["fmt_c1_sk"]
    return "(Deg4BlowCert.mk %s %d %s %s %s %s %s %s %s %s)" % (f(cb["zC"]), cb["radZ"], f(cb["aInv"]), f(cb["vCand"]), f(cb["u12Cand"]),
            f(cb["u13hCand"]), f(cb["u23hCand"]), fmt_o11(cb["o11"]), sk("XT", cb["killPlus"]), sk("XT", cb["killMinus"]))


def fmt_strat(sc):
    f = E.fmt_tk_c; sk = EM["fmt_c1_sk"]
    return "(StratumCert.mk %s %s %s %s %s)" % (f(sc["u12Cand"]), f(sc["u13hCand"]), f(sc["u23hCand"]),
            " ".join(sk("XT", sc[k]) for k in STRAT_KEYS), fmt_o11(sc["o11"]))


def emit_mixed_lean_tile(tile_id, Kd, tree, out_dir, chunk_sz=24):
    os.makedirs(out_dir, exist_ok=True)
    mp_ = "T1S_" + tile_id
    ns = "TTRGlue1.C1S." + tile_id
    fr = EM["fmt_frac_lean"]; fcls = EM["fmt_c1_cls"]
    anc = ["import C41Case1XTOps_v1", "namespace " + ns, "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops",
           "abbrev c1P : Nat := %d" % P, "abbrev c1K : Nat := %d" % K, "abbrev c1Kd : Nat := %d" % Kd, "abbrev c1S3h : Nat := %d" % EM["SQRT3_HALF"],
           "def p00 (rp ip : Nat) : Pt := Pt.mk rp 0 ip 0", "def p01 (rp iq : Nat) : Pt := Pt.mk rp 0 0 iq",
           "def p10 (rq ip : Nat) : Pt := Pt.mk 0 rq ip 0", "def p11 (rq iq : Nat) : Pt := Pt.mk 0 rq 0 iq",
           "def tk0 (co : List (List Pt)) : TK := TK.mk co [] 0", "end " + ns, ""]
    open(os.path.join(out_dir, mp_ + "_Anc.lean"), "w").write("\n".join(anc))
    leaves = []
    def assign(node):
        if node["leaf"] is not None:
            node["leaf_idx"] = len(leaves); leaves.append(node["leaf"])
        else:
            assign(node["children"][0]); assign(node["children"][1])
    assign(tree)
    part_mods = []
    final_leaf_lines = []
    opens = ("open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops Smale6AllMasses.C41Case1XTOps "
             "TTRGlue1.C1XT.Deg4Ops " + ns)
    for li, lf in enumerate(leaves):
        lp = "%s.L%d" % (ns, li)
        bc_s = "BaseCertC1XT.mk %s %s" % (E.fmt_tk_c(lf["bc"]["invDen"]), E.fmt_tk_c(lf["bc"]["invS"]))
        strip = lf["kind"] == "strip"
        cls_list = lf["normals"] if strip else lf["classes"]
        ncl = len(cls_list)
        n_chunks = (ncl + chunk_sz - 1) // chunk_sz
        d = ["import C41Case1XTOps_v1", "import TTRGlue1.C1XT.Deg4StripOpsV1", "import %s_Anc" % mp_, "namespace " + lp, opens,
             "def x0 : Pt := %s" % E.fmt_pt_c(lf["x0_pt"]), "def y0 : Pt := %s" % E.fmt_pt_c(lf["y0_pt"]),
             "def dx : Nat := %d" % lf["dx"], "def dy : Nat := %d" % lf["dy"], "def bc : BaseCertC1XT := " + bc_s,
             "def dc : Degen9Cert := " + E.fmt_d9_c(lf["dc"])]
        for k, c in enumerate(cls_list):
            d.append("def c%d : C1XTClassCert := %s" % (k, fcls("XT", c)))
        for ci in range(n_chunks):
            d.append("def cls%d : List C1XTClassCert := [" % ci + ", ".join("c%d" % k for k in range(ci * chunk_sz, min(ncl, (ci + 1) * chunk_sz))) + "]")
        d.append("def clsAll : List C1XTClassCert := " + " ++ ".join("cls%d" % ci for ci in range(n_chunks)))
        if strip:
            for k, cb in enumerate(lf["blows"]):
                d.append("def b%d : Deg4BlowCert := %s" % (k, fmt_blow(cb)))
            d.append("def blowsAll : List Deg4BlowCert := [b0, b1, b2, b3]")
            d.append("def sc : StratumCert := " + fmt_strat(lf["sc"]))
        d += ["end " + lp, ""]
        open(os.path.join(out_dir, "%s_L%d_D.lean" % (mp_, li)), "w").write("\n".join(d))
        if strip:
            stmt = "checkDeg4StripStruct c1P c1K c1Kd c1S3h x0 y0 dx dy bc dc clsAll blowsAll sc = true"
        else:
            stmt = "checkC1XTStruct c1P c1K c1Kd c1S3h x0 y0 dx dy bc dc clsAll = true"
        sm = ["import %s_L%d_D" % (mp_, li), "namespace " + lp, opens, "theorem okStruct : %s := by decide +kernel" % stmt, "end " + lp, ""]
        open(os.path.join(out_dir, "%s_L%d_S.lean" % (mp_, li)), "w").write("\n".join(sm))
        part_mods.append("%s_L%d_S" % (mp_, li))
        for ci in range(n_chunks):
            pm = ["import %s_L%d_D" % (mp_, li), "namespace " + lp, opens,
                  "theorem okP%d : checkC1XTClasses c1P c1K c1Kd c1S3h x0 y0 dx dy bc cls%d = true := by decide +kernel" % (ci, ci), "end " + lp, ""]
            open(os.path.join(out_dir, "%s_L%d_P%d.lean" % (mp_, li, ci)), "w").write("\n".join(pm))
            part_mods.append("%s_L%d_P%d" % (mp_, li, ci))
        if strip:
            bmod = ["import %s_L%d_D" % (mp_, li), "namespace " + lp, opens,
                    "theorem okB : checkDeg4BlowClasses c1P c1K c1Kd c1S3h x0 y0 dx dy bc blowsAll = true := by decide +kernel", "end " + lp, ""]
            open(os.path.join(out_dir, "%s_L%d_B.lean" % (mp_, li)), "w").write("\n".join(bmod))
            part_mods.append("%s_L%d_B" % (mp_, li))
        cur = "%s.okP0" % lp
        for ci in range(1, n_chunks):
            cur = "(Smale6AllMasses.C41Case1XT.checkC1XTClasses_append c1P c1K c1Kd c1S3h %s.x0 %s.y0 %s.dx %s.dy %s.bc _ _ %s %s.okP%d)" % (lp, lp, lp, lp, lp, cur, lp, ci)
        if strip:
            box = "TTRGlue1.C1XT.Deg4Box.boxCovered1_of_deg4strip (rfl : %s.x0.ip = %s.x0.iq) (rfl : %s.y0.ip = %s.y0.iq) %s.okStruct %s %s.okB" % (lp, lp, lp, lp, lp, cur, lp)
        else:
            box = "Smale6AllMasses.C41Case1XT.boxCovered1_of_c1xt (rfl : %s.x0.ip = %s.x0.iq) (rfl : %s.y0.ip = %s.y0.iq) %s.okStruct %s" % (lp, lp, lp, lp, lp, cur)
        final_leaf_lines += [
            "private lemma leaf_%d : BoxCovered1 C1Chart.XT %s %s %s %s := by" % (li, fr(lf["c1"]), fr(lf["c2"]), fr(lf["r1"]), fr(lf["r2"])),
            "  have h := " + box,
            "  exact box_of_eq h (by norm_num [%s.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [%s.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) "
            "(by norm_num [%s.dx, c1P]) (by norm_num [%s.dy, c1P])" % (lp, lp, lp, lp)]
    f = ["import Mathlib", "import C41Case1XT_v1", "import TTRGlue1.C1XT.Deg4StripBoxV1", "import %s_Anc" % mp_] + ["import " + m for m in part_mods]
    f += ["namespace %s.Final" % ns,
          "open TTR41CX.T1 R147KTTRW.C1NKB Smale6AllMasses.C41Case1XTOps Smale6AllMasses.C41Case1XT TTRGlue1.C1XT.Deg4Ops " + ns, "",
          "private lemma split_x {ch : C1Chart} {c1 c2 r1 r2 : Real}",
          "    (hL : BoxCovered1 ch (c1 - r1 / 2) c2 (r1 / 2) r2)",
          "    (hR : BoxCovered1 ch (c1 + r1 / 2) c2 (r1 / 2) r2) :",
          "    BoxCovered1 ch c1 c2 r1 r2 := by",
          "  intro p x y hp hin",
          "  have hx := abs_le.mp hin.1",
          "  rcases le_total x c1 with hle | hge",
          "  . exact hL p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)",
          "  . exact hR p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)", "",
          "private lemma split_y {ch : C1Chart} {c1 c2 r1 r2 : Real}",
          "    (hL : BoxCovered1 ch c1 (c2 - r2 / 2) r1 (r2 / 2))",
          "    (hR : BoxCovered1 ch c1 (c2 + r2 / 2) r1 (r2 / 2)) :",
          "    BoxCovered1 ch c1 c2 r1 r2 := by",
          "  intro p x y hp hin",
          "  have hy := abs_le.mp hin.2",
          "  rcases le_total (ch.snd y) c2 with hle | hge",
          "  . exact hL p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))",
          "  . exact hR p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))", "",
          "private lemma box_of_eq {ch : C1Chart} {c1 c2 r1 r2 c1' c2' r1' r2' : Real}",
          "    (h : BoxCovered1 ch c1 c2 r1 r2)",
          "    (h1 : c1 = c1') (h2 : c2 = c2') (h3 : r1 = r1') (h4 : r2 = r2') :",
          "    BoxCovered1 ch c1' c2' r1' r2' := by",
          "  subst h1; subst h2; subst h3; subst h4; exact h", ""]
    f += final_leaf_lines
    glue = []; cnt = [0]
    def node_nm(node):
        if node["leaf"] is not None:
            return "leaf_%d" % node["leaf_idx"]
        l = node_nm(node["children"][0]); r = node_nm(node["children"][1])
        nm = "cov_%d" % cnt[0]; cnt[0] += 1
        sp = "split_x" if node["split"] == "x" else "split_y"
        glue.append("private lemma %s : BoxCovered1 C1Chart.XT %s %s %s %s :=" % (nm, fr(node["c1"]), fr(node["c2"]), fr(node["r1"]), fr(node["r2"])))
        glue.append("  %s (box_of_eq %s (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (box_of_eq %s (by norm_num) (by norm_num) (by norm_num) (by norm_num))" % (sp, l, r))
        return nm
    root_nm = node_nm(tree)
    f += glue
    f += ["", "theorem tile_%s_covered : BoxCovered1 C1Chart.XT %s %s %s %s :=" % (tile_id, fr(tree["c1"]), fr(tree["c2"]), fr(tree["r1"]), fr(tree["r2"])),
          "  " + root_nm, "", "end %s.Final" % ns, "", "#print axioms %s.Final.tile_%s_covered" % (ns, tile_id), ""]
    open(os.path.join(out_dir, mp_ + "_Final.lean"), "w").write("\n".join(f))
    n_strip = sum(1 for lf in leaves if lf["kind"] == "strip")
    plan = dict(tile_id=tile_id, chart="XT", leaves=len(leaves), strip_leaves=n_strip, anc_mod=mp_ + "_Anc", part_mods=part_mods,
                data_mods=["%s_L%d_D" % (mp_, li) for li in range(len(leaves))], final_mod=mp_ + "_Final",
                final_thm="%s.Final.tile_%s_covered" % (ns, tile_id))
    open(os.path.join(out_dir, mp_ + "_plan.json"), "w").write(json.dumps(plan, indent=2) + "\n")
    # data are written as noncomputable definitions
    tot = 0
    for fn in sorted(os.listdir(out_dir)):
        if not fn.endswith(".lean"): continue
        pth = os.path.join(out_dir, fn)
        lines = open(pth).read().split("\n")
        out = []
        for ln in lines:
            if ln.startswith("def "):
                ln = "noncomputable " + ln; tot += 1
            out.append(ln)
        open(pth, "w").write("\n".join(out))


