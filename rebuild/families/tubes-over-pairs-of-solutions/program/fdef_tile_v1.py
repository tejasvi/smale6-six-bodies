"""Exact twin of the test of one tile for the reduced system (six of the equations and the divided determinant D2), and the choice of its numbers."""
#!/usr/bin/env python3
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np

PAR = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(1, PAR)
import same_numbers as SN  # noqa: E402
import lean_exact_check_v3 as LX  # noqa: E402
import lean_exact_check_tm5_v2 as T5  # noqa: E402
import fast_exact_tile_v1 as FT  # noqa: E402
import triv_bif_scan_v1 as TB  # noqa: E402

SC = LX.SC
fl, ce = LX.fl, LX.ce
COL_ROWS_DEF = {0: (0, 1, 4, 5), 1: (2, 3, 4, 5), 2: (0, 5, 6), 3: (1, 5, 6), 4: (2, 5, 6), 5: (3, 5, 6), 6: (4, 6)}
NEG_ONE = (-SC, 0)


# ---------------------------------------------------------------- exact (C80) evaluation
def evalFdef_Hyb(z_cub_i, x2_3, x3_3):
    f0, f1, f2, f3, f4, f5, _ = T5.evalF7_Hyb(z_cub_i, x2_3, x3_3)
    W2, W3, v02, v12, v03, v13, v23 = z_cub_i
    a = T5.tm5_mul53(T5.tm5_mul33(v02, v02), v02)
    b = T5.tm5_mul53(T5.tm5_mul33(v12, v12), v12)
    c = T5.tm5_mul53(T5.tm5_mul33(v03, v03), v03)
    d = T5.tm5_mul53(T5.tm5_mul33(v13, v13), v13)
    e = T5.tm5_mul53(T5.tm5_mul33(v23, v23), v23)
    x2_5, x3_5 = T5.tm5_of_tm3(x2_3), T5.tm5_of_tm3(x3_3)
    amc, bmd = T5.tm5_sub(a, c), T5.tm5_sub(b, d)
    s1, s2 = T5.tm5_sub(amc, bmd), T5.tm5_add(amc, bmd)
    P = T5.tm5_add(s1, T5.tm5_muli(T5.tm5_mul(x3_5, s2)))
    Q = T5.tm5_add(s1, T5.tm5_muli(T5.tm5_mul(x2_5, s2)))
    S = T5.tm5_addC(T5.tm5_sub(T5.tm5_add(a, d), e), NEG_ONE)
    adme = T5.tm5_sub(T5.tm5_mul(a, d), e)
    amb, apb = T5.tm5_sub(a, b), T5.tm5_add(a, b)
    G3 = T5.tm5_add(amb, T5.tm5_muli(T5.tm5_mul(x3_5, apb)))
    G2 = T5.tm5_add(amb, T5.tm5_muli(T5.tm5_mul(x2_5, apb)))
    m3 = T5.tm5_mul(x3_5, adme)
    m2 = T5.tm5_mul(x2_5, adme)
    R2 = T5.tm5_sub(T5.tm5_muli(T5.tm5_add(m3, m3)), T5.tm5_mul(S, G3))
    T2 = T5.tm5_sub(T5.tm5_muli(T5.tm5_add(m2, m2)), T5.tm5_mul(S, G2))
    D2 = T5.tm5_sub(T5.tm5_mul(Q, R2), T5.tm5_mul(P, T2))
    return f0, f1, f2, f3, f4, f5, D2


def evalJDef_TM2(uT, x2_2, x3_2):
    J = dict(LX.evalJ7Sparse_TM2(uT, x2_2, x3_2))
    for key in [(6, 0), (6, 1), (6, 2), (6, 3), (6, 5), (6, 6)]:
        J.pop(key, None)
    v02, v12, v03, v13, v23 = uT[2], uT[3], uT[4], uT[5], uT[6]
    q02, q12, q03, q13, q23 = [LX.tm2_mul(v, v) for v in (v02, v12, v03, v13, v23)]
    a, b, c, d, e = LX.tm2_mul(q02, v02), LX.tm2_mul(q12, v12), LX.tm2_mul(q03, v03), LX.tm2_mul(q13, v13), LX.tm2_mul(q23, v23)
    ix3, ix2 = LX.tm2_muli(x3_2), LX.tm2_muli(x2_2)
    al, alb = LX.tm2_addC(ix3, LX.C_ONE), LX.tm2_subFromC(LX.C_ONE, ix3)
    be, beb = LX.tm2_addC(ix2, LX.C_ONE), LX.tm2_subFromC(LX.C_ONE, ix2)
    amc, bmd = LX.tm2_sub(a, c), LX.tm2_sub(b, d)
    s1, s2 = LX.tm2_sub(amc, bmd), LX.tm2_add(amc, bmd)
    P = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x3_2, s2)))
    Q = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x2_2, s2)))
    S = LX.tm2_addC(LX.tm2_sub(LX.tm2_add(a, d), e), NEG_ONE)
    adme = LX.tm2_sub(LX.tm2_mul(a, d), e)
    amb, apb = LX.tm2_sub(a, b), LX.tm2_add(a, b)
    G3 = LX.tm2_add(amb, LX.tm2_muli(LX.tm2_mul(x3_2, apb)))
    G2 = LX.tm2_add(amb, LX.tm2_muli(LX.tm2_mul(x2_2, apb)))
    R2 = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x3_2, adme))), LX.tm2_mul(S, G3))
    T2 = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x2_2, adme))), LX.tm2_mul(S, G2))
    dR2a = LX.tm2_sub(LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x3_2, d))), G3), LX.tm2_mul(S, al))
    dR2b = LX.tm2_mul(S, alb)
    dR2d = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x3_2, a))), G3)
    dR2e = LX.tm2_sub(G3, LX.tm2_muli(LX.tm2_sc(2, x3_2)))
    dT2a = LX.tm2_sub(LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x2_2, d))), G2), LX.tm2_mul(S, be))
    dT2b = LX.tm2_mul(S, beb)
    dT2d = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x2_2, a))), G2)
    dT2e = LX.tm2_sub(G2, LX.tm2_muli(LX.tm2_sc(2, x2_2)))
    DDa = LX.tm2_sub(LX.tm2_add(LX.tm2_mul(be, R2), LX.tm2_mul(Q, dR2a)), LX.tm2_add(LX.tm2_mul(al, T2), LX.tm2_mul(P, dT2a)))
    DDb = LX.tm2_sub(LX.tm2_add(LX.tm2_mul(LX.tm2_neg(beb), R2), LX.tm2_mul(Q, dR2b)),
                     LX.tm2_add(LX.tm2_mul(LX.tm2_neg(alb), T2), LX.tm2_mul(P, dT2b)))
    DDc = LX.tm2_sub(LX.tm2_mul(LX.tm2_neg(be), R2), LX.tm2_mul(LX.tm2_neg(al), T2))
    DDd = LX.tm2_sub(LX.tm2_add(LX.tm2_mul(beb, R2), LX.tm2_mul(Q, dR2d)), LX.tm2_add(LX.tm2_mul(alb, T2), LX.tm2_mul(P, dT2d)))
    DDe = LX.tm2_sub(LX.tm2_mul(Q, dR2e), LX.tm2_mul(P, dT2e))
    J[(6, 2)] = LX.tm2_mul(DDa, LX.tm2_sc(3, q02))
    J[(6, 3)] = LX.tm2_mul(DDb, LX.tm2_sc(3, q12))
    J[(6, 4)] = LX.tm2_mul(DDc, LX.tm2_sc(3, q03))
    J[(6, 5)] = LX.tm2_mul(DDd, LX.tm2_sc(3, q13))
    J[(6, 6)] = LX.tm2_mul(DDe, LX.tm2_sc(3, q23))
    return J


def modeC_kill_exact(uC, x2_2, x3_2):
    a = LX.tm2_mul(LX.tm2_mul(uC[2], uC[2]), uC[2])
    b = LX.tm2_mul(LX.tm2_mul(uC[3], uC[3]), uC[3])
    c = LX.tm2_mul(LX.tm2_mul(uC[4], uC[4]), uC[4])
    d = LX.tm2_mul(LX.tm2_mul(uC[5], uC[5]), uC[5])
    e = LX.tm2_mul(LX.tm2_mul(uC[6], uC[6]), uC[6])
    amc, bmd = LX.tm2_sub(a, c), LX.tm2_sub(b, d)
    s1, s2 = LX.tm2_sub(amc, bmd), LX.tm2_add(amc, bmd)
    P = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x3_2, s2)))
    den2 = LX.tm2_muli(LX.tm2_mul(LX.tm2_mul(LX.tm2_sub(x2_2, x3_2), LX.tm2_sub(a, e)), bmd))
    P2 = LX.tm2_mul(LX.tm2_mul(LX.tm2_subFromC(LX.C_ONE, d), P), LX.tm2_conj(den2))
    im2, re2 = LX.tm2_encIm(P2), LX.tm2_encRe(P2)
    if 0 < im2[0] or im2[1] < 0 or re2[1] < 0:
        return True, "m2"
    Q = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x2_2, s2)))
    den3 = LX.tm2_muli(LX.tm2_mul(LX.tm2_mul(LX.tm2_sub(x3_2, x2_2), bmd), LX.tm2_sub(c, e)))
    P3 = LX.tm2_mul(LX.tm2_mul(LX.tm2_subFromC(LX.C_ONE, b), Q), LX.tm2_conj(den3))
    im3, re3 = LX.tm2_encIm(P3), LX.tm2_encRe(P3)
    if 0 < im3[0] or im3[1] < 0 or re3[1] < 0:
        return True, "m3"
    den3Sq = LX.tm2_mul(den3, LX.tm2_conj(den3))
    gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
    return (0 < gap[0]), "gap"


def exact_fdef_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc):
    """Exact mirror of the planned checkTileDef (killKind 6): returns (ok, rCert, rTube, sc, info)."""
    if not (hw2_i > 0 and hw3_i > 0 and all(p[1] >= 0 for p in z_cub_i)):
        return False, 0, 0, None, "pos"
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    fs = evalFdef_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [T5.rowDotF_Hyb(Y_lin_i[i], *fs) for i in range(7)]

    def try_sc(sc_cur):
        alpha_i = max(ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7))
        M_last = None
        for mult_num in (23, 35, 60):
            r_tube_i = max((alpha_i * mult_num) // 10 + (1 << 24), 1 << 28)
            uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_cur[i], SC)) for i in range(7)]
            J = evalJDef_TM2(uTube, x2_2, x3_2)
            rho_nums = []
            M = np.zeros((7, 7), dtype=np.float64)
            bad = False
            for i in range(7):
                r = Y_lin_i[i]; rho_n = 0
                for c in range(7):
                    ms = COL_ROWS_DEF[c]
                    acc = LX.tm2_mulLin(r[ms[0]], J[(ms[0], c)])
                    for m in ms[1:]:
                        acc = LX.tm2_add(acc, LX.tm2_mulLin(r[m], J[(m, c)]))
                    q = LX.tm2_subFromC(LX.C_ONE, acc) if c == i else acc
                    u_qc = LX.tm2_absUb(q)
                    M[i, c] = u_qc / float(SC) + 1e-18
                    rho_n += ce(u_qc * sc_cur[c], sc_cur[i])
                if 100 * rho_n >= 60 * SC:
                    bad = True
                rho_nums.append(rho_n)
            M_last = M
            if bad:
                if mult_num == 23:
                    return False, 0, 0, "rho=%.3f" % (max(rho_nums) / SC), M
                continue
            r_cert_req = 1 << 22
            for i in range(7):
                denom = SC - rho_nums[i]
                rc_lo_need = ce((yf_ubs[i] + 2) * SC, denom) + 4
                r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc_cur[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok_k = True
            for i in range(7):
                rtI = fl(r_tube_i * sc_cur[i], SC)
                rcLoI = fl(r_cert_i * sc_cur[i], SC)
                rcI = ce(r_cert_i * sc_cur[i], SC)
                if not (10 < rtI and 0 < rcLoI and 100 * rcI < 70 * rtI and 100 * rho_nums[i] < 60 * SC and
                        100 * (yf_ubs[i] + ce(rho_nums[i] * rtI, SC)) < 85 * rtI and
                        yf_ubs[i] + ce(rho_nums[i] * rcLoI, SC) < rcLoI):
                    ok_k = False; break
            if not ok_k:
                continue
            uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc_cur[i], SC)) for i in range(7)]
            okc, why = modeC_kill_exact(uCert, x2_2, x3_2)
            if not okc:
                return False, 0, 0, "modeC_fail", None
            return True, r_cert_i, r_tube_i, "ok_%.3f_%s" % (max(rho_nums) / SC, why), None
        return False, 0, 0, "kraw", M_last

    sc_base = [max(1, FT.f64_to_i80(s)) for s in base_sc]
    ok, rc, rt, inf, M = try_sc(sc_base)
    if ok:
        return True, rc, rt, sc_base, inf
    if M is not None:
        v = np.array(base_sc, dtype=np.float64)
        for _ in range(10):
            v = SN.mul(M, v)
            nrm = float(np.linalg.norm(v))
            if nrm > 0:
                v /= nrm
        med = float(np.median(v))
        v = np.clip(v, med * 1e-3, med * 1e3)
        sc_pf = [max(1, FT.f64_to_i80(float(s))) for s in v]
        ok2, rc2, rt2, inf2, _ = try_sc(sc_pf)
        if ok2:
            return True, rc2, rt2, sc_pf, "pf_" + inf2
        return False, 0, 0, None, "pf_" + inf2
    return False, 0, 0, None, inf


# ---------------------------------------------------------------- complex128 witness (numpy TM3)
def np_mul(a, b):
    return FT.np_tm3_mul(a, b)


def np_fdef_tm3(z, x2, x3):
    F = FT.np_eval_F7_tm3(z, x2, x3)
    v02, v12, v03, v13, v23 = z[2], z[3], z[4], z[5], z[6]
    a = np_mul(np_mul(v02, v02), v02); b = np_mul(np_mul(v12, v12), v12)
    c = np_mul(np_mul(v03, v03), v03); d = np_mul(np_mul(v13, v13), v13); e = np_mul(np_mul(v23, v23), v23)
    ONE = np.zeros(10, dtype=np.complex128); ONE[0] = 1.0
    amc, bmd = a - c, b - d
    s1, s2 = amc - bmd, amc + bmd
    P = s1 + 1j * np_mul(x3, s2); Q = s1 + 1j * np_mul(x2, s2)
    S = a + d - e - ONE; adme = np_mul(a, d) - e
    G3 = (a - b) + 1j * np_mul(x3, a + b); G2 = (a - b) + 1j * np_mul(x2, a + b)
    R2 = 2j * np_mul(x3, adme) - np_mul(S, G3); T2 = 2j * np_mul(x2, adme) - np_mul(S, G2)
    F[6] = np_mul(Q, R2) - np_mul(P, T2)
    return F


def fdef_point(z, x2, x3):
    """Fdef value and dense Jacobian at a point (complex128)."""
    F, J = TB.f7_j7_batch(z[None, :], x2, x3)
    F, J = F[0].copy(), J[0].copy()
    W2, W3, v02, v12, v03, v13, v23 = z
    a, b, c, d, e = v02 ** 3, v12 ** 3, v03 ** 3, v13 ** 3, v23 ** 3
    al, alb, be, beb = 1 + 1j * x3, 1 - 1j * x3, 1 + 1j * x2, 1 - 1j * x2
    P = (a - c - b + d) + 1j * x3 * (a - c + b - d); Q = (a - c - b + d) + 1j * x2 * (a - c + b - d)
    S = a + d - e - 1; adme = a * d - e
    G3 = (a - b) + 1j * x3 * (a + b); G2 = (a - b) + 1j * x2 * (a + b)
    R2 = 2j * x3 * adme - S * G3; T2 = 2j * x2 * adme - S * G2
    F[6] = Q * R2 - P * T2
    dR2 = {"a": 2j * x3 * d - G3 - S * al, "b": S * alb, "d": 2j * x3 * a - G3, "e": -2j * x3 + G3}
    dT2 = {"a": 2j * x2 * d - G2 - S * be, "b": S * beb, "d": 2j * x2 * a - G2, "e": -2j * x2 + G2}
    DD = {"a": be * R2 + Q * dR2["a"] - al * T2 - P * dT2["a"],
          "b": -beb * R2 + Q * dR2["b"] + alb * T2 - P * dT2["b"],
          "c": -be * R2 + al * T2,
          "d": beb * R2 + Q * dR2["d"] - alb * T2 - P * dT2["d"],
          "e": Q * dR2["e"] - P * dT2["e"]}
    J[6, :] = 0
    J[6, 2] = DD["a"] * 3 * v02 ** 2; J[6, 3] = DD["b"] * 3 * v12 ** 2; J[6, 4] = DD["c"] * 3 * v03 ** 2
    J[6, 5] = DD["d"] * 3 * v13 ** 2; J[6, 6] = DD["e"] * 3 * v23 ** 2
    return F, J


def newton_fdef(z, x2, x3, iters=30):
    for _ in range(iters):
        F, J = fdef_point(z, x2, x3)
        try:
            dz = np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            return None
        z = z - dz
        if np.max(np.abs(dz)) < 1e-13 * (1 + np.max(np.abs(z))):
            return z
    return z if np.max(np.abs(fdef_point(z, x2, x3)[0])) < 1e-9 else None


def jdef_lin(z_cub, x2_t, x3_t, h=1e-6):
    """Linear (u, v) parts of the Fdef Jacobian along the TM3 centre (finite differences of the exact point Jacobian)."""
    def at(u, v):
        zz = np.array([z_cub[k, 0] + z_cub[k, 1] * u + z_cub[k, 2] * v for k in range(7)])
        return fdef_point(zz, (x2_t[0] + x2_t[1] * u).real, (x3_t[0] + x3_t[2] * v).real)[1]
    J0 = at(0, 0)
    return J0, (at(h, 0) - at(-h, 0)) / (2 * h), (at(0, h) - at(0, -h)) / (2 * h)


def build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi):
    x2c, x3c = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    hw2, hw3 = float((x2hi - x2lo) / 2), float((x3hi - x3lo) / 2)
    zm = newton_fdef(z_seed.copy(), x2c, x3c)
    if zm is None:
        return None
    _, Jc = fdef_point(zm, x2c, x3c)
    try:
        Y0 = np.linalg.inv(Jc)
    except np.linalg.LinAlgError:
        return None
    x2_t = np.zeros(10, dtype=np.complex128); x2_t[0] = x2c; x2_t[1] = hw2
    x3_t = np.zeros(10, dtype=np.complex128); x3_t[0] = x3c; x3_t[2] = hw3
    z_cub = np.zeros((7, 10), dtype=np.complex128); z_cub[:, 0] = zm
    F0 = np_fdef_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 1] = -SN.mul(Y0, F0[:, 1]); z_cub[:, 2] = -SN.mul(Y0, F0[:, 2])
    F1 = np_fdef_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 3] = -SN.mul(Y0, F1[:, 3]); z_cub[:, 4] = -SN.mul(Y0, F1[:, 4]); z_cub[:, 5] = -SN.mul(Y0, F1[:, 5])
    F2 = np_fdef_tm3(z_cub, x2_t, x3_t)
    for m in (6, 7, 8, 9):
        z_cub[:, m] = -SN.mul(Y0, F2[:, m])
    _, J1, J2 = jdef_lin(z_cub, x2_t, x3_t)
    Y1 = -SN.mul(SN.mul(Y0, J1), Y0); Y2 = -SN.mul(SN.mul(Y0, J2), Y0)
    z_cub_i = [([FT.c128_to_c80(z_cub[i, m]) for m in range(10)], 0) for i in range(7)]
    Y_lin_i = [[(FT.c128_to_c80(Y0[i, j]), FT.c128_to_c80(Y1[i, j]), FT.c128_to_c80(Y2[i, j])) for j in range(7)] for i in range(7)]
    base_sc = [max(abs(zm[k]), 0.1) for k in range(7)]
    return z_cub_i, Y_lin_i, zm, base_sc


# ---------------------------------------------------------------- driver
def run_tree(z_seed, x2lo, x2hi, x3lo, x3hi, depth, maxdepth, stats):
    w = build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi)
    if w is not None:
        z_cub_i, Y_lin_i, zm, base_sc = w
        t0 = time.time()
        res = exact_fdef_tune(int((x2lo + x2hi) / 2 * SC), int((x2hi - x2lo) / 2 * SC), int((x3lo + x3hi) / 2 * SC),
                              int((x3hi - x3lo) / 2 * SC), z_cub_i, Y_lin_i, base_sc)
        stats["check_s"] += time.time() - t0
        if res[0]:
            stats["leaves"] += 1
            stats["depth"][depth] = stats["depth"].get(depth, 0) + 1
            stats["info"][res[4][:12]] = stats["info"].get(res[4][:12], 0) + 1
            return True
        stats["fail"][res[4]] = stats["fail"].get(res[4], 0) + 1
        z_seed = zm
    if depth >= maxdepth:
        stats["dead"].append([float(x2lo), float(x2hi), float(x3lo), float(x3hi)])
        return False
    ok = True
    if (x2hi - x2lo) >= (x3hi - x3lo):
        xm = (x2lo + x2hi) / 2
        ok &= run_tree(z_seed, x2lo, xm, x3lo, x3hi, depth + 1, maxdepth, stats)
        ok &= run_tree(z_seed, xm, x2hi, x3lo, x3hi, depth + 1, maxdepth, stats)
    else:
        ym = (x3lo + x3hi) / 2
        ok &= run_tree(z_seed, x2lo, x2hi, x3lo, ym, depth + 1, maxdepth, stats)
        ok &= run_tree(z_seed, x2lo, x2hi, ym, x3hi, depth + 1, maxdepth, stats)
    return ok


def main():
    cid, kgen = int(sys.argv[1]), int(sys.argv[2])
    x2lo, x2hi, x3lo, x3hi = [Fraction(s) for s in sys.argv[3:7]]
    maxdepth, out = int(sys.argv[7]), sys.argv[8]
    meta = {m["cid"]: m for m in json.load(open(PAR + "/hpure_giant354_bfs_meta_v1.json"))}
    b = [float(Fraction(s)) for s in meta[cid]["box"]]
    xc, yc = (b[0] + b[1]) / 2, (b[2] + b[3]) / 2
    Z = np.load(PAR + "/hpure_giant354_bfs_seeds_v1.npz")[f"c{cid}"].astype(np.complex128)
    z = newton_fdef(Z[kgen].copy(), xc, yc)
    # march with Fdef Newton (regular for the genuine root) to the target box centre
    tx, ty = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    for s in range(1, 41):
        t = s / 40
        z = newton_fdef(z, (1 - t) * xc + t * tx, (1 - t) * yc + t * ty, iters=20)
        if z is None:
            print("march failed at step", s); return
    stats = dict(leaves=0, depth={}, fail={}, info={}, dead=[], check_s=0.0)
    t0 = time.time()
    ok = run_tree(z, x2lo, x2hi, x3lo, x3hi, 0, maxdepth, stats)
    stats["wall_s"] = time.time() - t0
    stats["ok"] = ok
    stats["dead"] = stats["dead"][:20]
    print(json.dumps(dict(cid=cid, kgen=kgen, box=[str(x2lo), str(x2hi), str(x3lo), str(x3hi)], **stats), default=str))
    json.dump(dict(cid=cid, kgen=kgen, **stats), open(out, "w"), default=str)


if __name__ == "__main__":
    main()
