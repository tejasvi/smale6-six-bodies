"""Older generator of tiles; its seam tests and its printing are used here."""
#!/usr/bin/env python3
import argparse
import json
import math
import multiprocessing as mp
import os
import pathlib
import sys
import time
from fractions import Fraction
import numpy as np

os.environ["OPENBLAS_NUM_THREADS"] = "1"
BASE = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(0, str(BASE))

import pilot20_dyadic_hpure_v3 as P3
import lean_exact_check_v3 as LX
import fast_exact_tile_v1 as FT
import lean_exact_check_tm5_v2 as T5

SC = LX.SC
fl = LX.fl
ce = LX.ce
norm1 = T5.norm1


# ---------- Bit-for-bit exact `checkGenuineKillFactored_TM2` matching HpureTM5Res_v2.lean ----------
def inv_precond_lin2_exact(d_tm2):
    a0r, a0i = d_tm2[0][0]
    n2 = a0r * a0r + a0i * a0i
    if n2 == 0:
        return ((SC, 0), (0, 0), (0, 0))
    sc2 = SC * SC
    q0 = (fl(a0r * sc2, n2), fl(-a0i * sc2, n2))
    def cmul(x, y):
        return (fl(x[0] * y[0] - x[1] * y[1], SC), fl(x[0] * y[1] + x[1] * y[0], SC))
    q02 = cmul(q0, q0)
    t1 = cmul(d_tm2[0][1], q02)
    t2 = cmul(d_tm2[0][2], q02)
    return (q0, (-t1[0], -t1[1]), (-t2[0], -t2[1]))


def check_genuine_kill_factored_exact(uCert, x2_2, x3_2):
    W2, W3 = uCert[0], uCert[1]
    a = LX.tm2_mul(LX.tm2_mul(uCert[2], uCert[2]), uCert[2])
    b = LX.tm2_mul(LX.tm2_mul(uCert[3], uCert[3]), uCert[3])
    c = LX.tm2_mul(LX.tm2_mul(uCert[4], uCert[4]), uCert[4])
    d = LX.tm2_mul(LX.tm2_mul(uCert[5], uCert[5]), uCert[5])
    A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(W2, W3), x2_2), x3_2)
    iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, W2), LX.tm2_mul(x2_2, W3)))
    d0 = LX.tm2_half(LX.tm2_sub(A, iB)); d1 = LX.tm2_half(LX.tm2_add(A, iB))
    d10mN = LX.tm2_sub(LX.tm2_mul(d1, LX.tm2_subFromC(LX.C_ONE, a)), LX.tm2_mul(d0, LX.tm2_subFromC(LX.C_ONE, b)))
    d1d0 = LX.tm2_mul(d1, d0)
    n2 = LX.tm2_mul(LX.tm2_sub(W3, x3_2), d10mN)
    den2 = LX.tm2_mul(d1d0, LX.tm2_sub(b, a))
    n3 = LX.tm2_mul(LX.tm2_sub(x2_2, W2), d10mN)
    den3 = LX.tm2_mul(d1d0, LX.tm2_sub(d, c))
    q2 = inv_precond_lin2_exact(den2)
    q3 = inv_precond_lin2_exact(den3)
    qn2 = LX.tm2_mulLin(q2, n2); qden2 = LX.tm2_mulLin(q2, den2)
    qn3 = LX.tm2_mulLin(q3, n3); qden3 = LX.tm2_mulLin(q3, den3)
    P2t = LX.tm2_mul(qn2, LX.tm2_conj(qden2))
    P3t = LX.tm2_mul(qn3, LX.tm2_conj(qden3))
    p2im, p3im = LX.tm2_encIm(P2t), LX.tm2_encIm(P3t)
    p2re, p3re = LX.tm2_encRe(P2t), LX.tm2_encRe(P3t)
    den3Sq = LX.tm2_mul(qden3, LX.tm2_conj(qden3))
    gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3t, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
    return 0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or p3im[1] < 0 or p2re[1] < 0 or p3re[1] < 0 or 0 < gap[0]


def exact_check_tile_hyb_full(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kill_kind, need_sigma):
    """Exact mirror of `HpureTM5Res_v2.checkTileHyb` (including `|| checkGenuineKillFactored_TM2`)
    and `checkD0D1Nz` with tight `r_tube` + joint `(yf, PF)` scaling."""
    if not (hw2_i > 0 and hw3_i > 0 and all(p[1] >= 0 for p in z_cub_i)):
        return False, None, "pos"
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    f0, f1, f2, f3, f4, f5, f6 = T5.evalF7_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [T5.rowDotF_Hyb(Y_lin_i[i], f0, f1, f2, f3, f4, f5, f6) for i in range(7)]

    def try_sc(sc_cur):
        alpha_i = max(ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7))
        last_M = None; last_err = "kraw"
        # Try generous r_tube FIRST (for wide seam margin!) and tighten down to 2.3x only if rho >= 0.60!
        for mult_num in (65, 42, 30, 23):
            r_tube_i = max((alpha_i * mult_num) // 10 + (1 << 24), 1 << 28)
            uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_cur[i], SC)) for i in range(7)]
            J = LX.evalJ7Sparse_TM2(uTube, x2_2, x3_2)
            rho_nums = []
            M = np.zeros((7, 7), dtype=np.float64)
            bad = False
            for i in range(7):
                r = Y_lin_i[i]; rho_n = 0
                for c in range(7):
                    ms = LX.COL_ROWS[c]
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
            if bad:
                last_M = M; last_err = f"rho={max(rho_nums)/SC:.3f}"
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
                if not (10 < rtI and 0 < rcLoI and 100 * rcI < 70 * rtI and
                        100 * rho_nums[i] < 60 * SC and
                        100 * (yf_ubs[i] + ce(rho_nums[i] * rtI, SC)) < 85 * rtI and
                        yf_ubs[i] + ce(rho_nums[i] * rcLoI, SC) < rcLoI):
                    ok_k = False; break
            if not ok_k:
                continue
            if need_sigma or kill_kind == 3:
                A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(uTube[0], uTube[1]), x2_2), x3_2)
                iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, uTube[0]), LX.tm2_mul(x2_2, uTube[1])))
                d0 = LX.tm2_half(LX.tm2_sub(A, iB)); d1 = LX.tm2_half(LX.tm2_add(A, iB))
                if not (0 < LX.tm2_absLb(d0) and 0 < LX.tm2_absLb(d1)):
                    return False, None, "d0d1_nz", None
            if kill_kind == 0:
                uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc_cur[i], SC)) for i in range(7)]
                W2, W3 = uCert[0], uCert[1]
                a = LX.tm2_mul(LX.tm2_mul(uCert[2], uCert[2]), uCert[2])
                b = LX.tm2_mul(LX.tm2_mul(uCert[3], uCert[3]), uCert[3])
                c = LX.tm2_mul(LX.tm2_mul(uCert[4], uCert[4]), uCert[4])
                A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(W2, W3), x2_2), x3_2)
                iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, W2), LX.tm2_mul(x2_2, W3)))
                d0 = LX.tm2_half(LX.tm2_sub(A, iB)); d1 = LX.tm2_half(LX.tm2_add(A, iB))
                N = LX.tm2_sub(LX.tm2_mul(d1, a), LX.tm2_mul(d0, b))
                d10mN = LX.tm2_sub(iB, N)
                n2 = LX.tm2_mul(LX.tm2_sub(W3, x3_2), d10mN)
                den2 = LX.tm2_mul(d1, LX.tm2_sub(LX.tm2_mul(iB, a), N))
                n3 = LX.tm2_mul(LX.tm2_sub(x2_2, W2), d10mN)
                den3 = LX.tm2_mul(d1, LX.tm2_sub(LX.tm2_mul(iB, c), N))
                P2t = LX.tm2_mul(n2, LX.tm2_conj(den2)); P3t = LX.tm2_mul(n3, LX.tm2_conj(den3))
                p2im, p3im = LX.tm2_encIm(P2t), LX.tm2_encIm(P3t)
                p2re, p3re = LX.tm2_encRe(P2t), LX.tm2_encRe(P3t)
                den3Sq = LX.tm2_mul(den3, LX.tm2_conj(den3))
                gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3t, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
                std_ok = (0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or p3im[1] < 0 or p2re[1] < 0 or p3re[1] < 0 or 0 < gap[0])
                if not std_ok and not check_genuine_kill_factored_exact(uCert, x2_2, x3_2):
                    return False, None, "mass_kill", None
            elif kill_kind == 1:
                rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
                Ls = [LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x2_3), LX.tm3_subFromC(LX.C_I, x2_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x2_3), LX.tm3_subFromC(LX.C_NEGI, x2_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x3_3), LX.tm3_subFromC(LX.C_I, x3_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x3_3), LX.tm3_subFromC(LX.C_NEGI, x3_3)),
                      LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(x2_3, x3_3))]
                if not (LX.tm3_absUb(LX.tm3_sub(z_cub_i[0], x2_3)) < rts[0] and
                        LX.tm3_absUb(LX.tm3_sub(z_cub_i[1], x3_3)) < rts[1]):
                    return False, None, "col_W", None
                for idx, L in enumerate(Ls):
                    v0 = z_cub_i[2 + idx]; R = rts[2 + idx]
                    fUb = LX.tm3_absUb(LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v0, v0), L), LX.C_FOUR))
                    v0_2, l_2 = LX.tm3_toTM2(v0), LX.tm3_toTM2(L)
                    lUb = LX.tm2_absUb(l_2); lb = LX.tm2_absLb(LX.tm2_sc(2, LX.tm2_mul(v0_2, l_2)))
                    if not (0 < R and R < LX.tm2_absLb(v0_2) and 0 < lb and fUb * SC + ce(lUb * R, SC) * R < lb * R):
                        return False, None, f"col_v{idx}", None
            elif kill_kind == 2:
                rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
                if not (LX.tm3_absUb(LX.tm3_add(z_cub_i[0], x2_3)) < rts[0] and
                        LX.tm3_absUb(LX.tm3_add(z_cub_i[1], x3_3)) < rts[1]):
                    return False, None, "rk_W", None
                L2 = LX.tm3_neg(LX.tm3_addC(LX.tm3_mul(x2_3, x2_3), LX.C_ONE))
                L3 = LX.tm3_neg(LX.tm3_addC(LX.tm3_mul(x3_3, x3_3), LX.C_ONE))
                L23 = LX.tm3_neg(LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(x2_3, x3_3)))
                def chk1d(v0, L, R):
                    fUb = LX.tm3_absUb(LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v0, v0), L), LX.C_FOUR))
                    v0_2, l_2 = LX.tm3_toTM2(v0), LX.tm3_toTM2(L)
                    lUb = LX.tm2_absUb(l_2); lb = LX.tm2_absLb(LX.tm2_sc(2, LX.tm2_mul(v0_2, l_2)))
                    return 0 < R and R < LX.tm2_absLb(v0_2) and 0 < lb and fUb * SC + ce(lUb * R, SC) * R < lb * R
                r2m = min(rts[2], rts[3]) - LX.tm3_absUb(LX.tm3_sub(z_cub_i[2], z_cub_i[3]))
                r3m = min(rts[4], rts[5]) - LX.tm3_absUb(LX.tm3_sub(z_cub_i[4], z_cub_i[5]))
                if not (chk1d(z_cub_i[2], L2, r2m) and chk1d(z_cub_i[4], L3, r3m) and chk1d(z_cub_i[6], L23, rts[6])):
                    return False, None, "rk_v", None
            elif kill_kind == 3:
                def ok_pair(p, q, scp, scq):
                    rcp = ce(r_cert_i * scp, SC)
                    rtq = fl(r_tube_i * scq, SC)
                    pc = ([(c[0], -c[1]) for c in p[0]], p[1])
                    return LX.tm3_absUb(LX.tm3_sub(pc, q)) + rcp < rtq
                if not (ok_pair(z_cub_i[0], z_cub_i[0], sc_cur[0], sc_cur[0]) and
                        ok_pair(z_cub_i[1], z_cub_i[1], sc_cur[1], sc_cur[1]) and
                        ok_pair(z_cub_i[2], z_cub_i[3], sc_cur[2], sc_cur[3]) and
                        ok_pair(z_cub_i[3], z_cub_i[2], sc_cur[3], sc_cur[2]) and
                        ok_pair(z_cub_i[4], z_cub_i[5], sc_cur[4], sc_cur[5]) and
                        ok_pair(z_cub_i[5], z_cub_i[4], sc_cur[5], sc_cur[4]) and
                        ok_pair(z_cub_i[6], z_cub_i[6], sc_cur[6], sc_cur[6])):
                    return False, None, "sig_fix", None
            tile_rec = dict(
                x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i,
                zCub=z_cub_i, Y=Y_lin_i, rCert=r_cert_i, rTube=r_tube_i,
                sc=sc_cur, killKind=kill_kind, needSigma=need_sigma,
                max_rho=max(rho_nums) / float(SC),
            )
            return True, tile_rec, "ok", None
        return False, None, last_err, last_M

    sc_base = [max(1, FT.f64_to_i80(s)) for s in base_sc]
    ok, rec, inf, M = try_sc(sc_base)
    if ok:
        return True, rec, inf
    if M is not None:
        v = np.array(base_sc, dtype=np.float64)
        yf_f = np.array([float(y) / float(SC) for y in yf_ubs], dtype=np.float64)
        yn = float(np.linalg.norm(yf_f)) + 1e-30
        for _ in range(10):
            v = M @ v + 0.3 * yf_f * (float(np.linalg.norm(v)) / yn)
            nrm = float(np.linalg.norm(v))
            if nrm > 0:
                v /= nrm
        med = float(np.median(v))
        v = np.clip(v, med * 1e-3, med * 1e3)
        sc_pf = [max(1, FT.f64_to_i80(float(s))) for s in v]
        ok2, rec2, inf2, _ = try_sc(sc_pf)
        if ok2:
            return True, rec2, f"pf_{inf2}"
        return False, None, f"pf_{inf2}"
    return False, None, inf


# ---------- Bit-for-bit exact `checkSubSeg` / `checkSeamsFuel` mirror ----------
def c80_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c80_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def c80_scale(k, a): return (k * a[0], k * a[1])


def edge_poly_1d_exact(p, axis_x2: bool, fv: int, sm: int, sh: int):
    a = p[0]
    fv2 = fv * fv; fv3 = fv2 * fv
    if axis_x2:
        q0 = c80_add(c80_add(a[0], c80_scale(fv, a[1])), c80_add(c80_scale(fv2, a[3]), c80_scale(fv3, a[6])))
        q1 = c80_add(c80_add(a[2], c80_scale(fv, a[4])), c80_scale(fv2, a[7]))
        q2 = c80_add(a[5], c80_scale(fv, a[8]))
        q3 = a[9]
    else:
        q0 = c80_add(c80_add(a[0], c80_scale(fv, a[2])), c80_add(c80_scale(fv2, a[5]), c80_scale(fv3, a[9])))
        q1 = c80_add(c80_add(a[1], c80_scale(fv, a[4])), c80_scale(fv2, a[8]))
        q2 = c80_add(a[3], c80_scale(fv, a[7]))
        q3 = a[6]
    def scC(k, c): return (fl(k * c[0], SC), fl(k * c[1], SC))
    sm2 = fl(sm * sm, SC); sm3 = fl(sm2 * sm, SC)
    sh2 = fl(sh * sh, SC); sh3 = fl(sh2 * sh, SC)
    c0 = c80_add(c80_add(q0, scC(sm, q1)), c80_add(scC(sm2, q2), scC(sm3, q3)))
    c1 = scC(sh, c80_add(c80_add(q1, scC(2 * sm, q2)), scC(3 * sm2, q3)))
    c2 = scC(sh2, c80_add(q2, scC(3 * sm, q3)))
    c3 = scC(sh3, q3)
    return (c0, c1, c2, c3, p[1] + 32)


def dyadic_seg_ok_exact(sm: int, sh: int) -> bool:
    sm2 = fl(sm * sm, SC); sm3 = fl(sm2 * sm, SC)
    sh2 = fl(sh * sh, SC); sh3 = fl(sh2 * sh, SC)
    return (0 < sh and abs(sm) + sh <= SC and
            sm2 * SC == sm * sm and sm3 * SC == sm2 * sm and
            sh2 * SC == sh * sh and sh3 * SC == sh2 * sh)


def check_seam_edge_exact(T1, T2, axis_x2: bool, sm1: int, sh1: int, sm2: int, sh2: int) -> bool:
    if not (dyadic_seg_ok_exact(sm1, sh1) and dyadic_seg_ok_exact(sm2, sh2)):
        return False
    def check_dir(a, b, fvA, fvB, smA, shA, smB, shB):
        for i in range(7):
            a0, a1, a2, a3, ea = edge_poly_1d_exact(a["zCub"][i], axis_x2, fvA, smA, shA)
            b0, b1, b2, b3, eb = edge_poly_1d_exact(b["zCub"][i], axis_x2, fvB, smB, shB)
            diff = norm1(c80_sub(a0, b0)) + norm1(c80_sub(a1, b1)) + norm1(c80_sub(a2, b2)) + norm1(c80_sub(a3, b3)) + ea + eb
            rcA = ce(a["rCert"] * a["sc"][i], SC)
            rtB = fl(b["rTube"] * b["sc"][i], SC)
            if not (diff + rcA < rtB):
                return False
        return True
    return check_dir(T1, T2, 1, -1, sm1, sh1, sm2, sh2) or check_dir(T2, T1, -1, 1, sm2, sh2, sm1, sh1)


def check_subseg_exact(T1, T2, axis_x2: bool, segLo: int, segHi: int) -> bool:
    mid = fl(segLo + segHi, 2); half = fl(segHi - segLo, 2)
    tc1, hw1 = (T1["x3c"], T1["hw3"]) if axis_x2 else (T1["x2c"], T1["hw2"])
    tc2, hw2 = (T2["x3c"], T2["hw3"]) if axis_x2 else (T2["x2c"], T2["hw2"])
    sm1 = fl((mid - tc1) * SC, hw1); sh1 = fl(half * SC, hw1)
    sm2 = fl((mid - tc2) * SC, hw2); sh2 = fl(half * SC, hw2)
    return (segLo < segHi and 2 * mid == segLo + segHi and 2 * half == segHi - segLo and
            0 < hw1 and 0 < hw2 and
            sm1 * hw1 == (mid - tc1) * SC and sh1 * hw1 == half * SC and
            sm2 * hw2 == (mid - tc2) * SC and sh2 * hw2 == half * SC and
            check_seam_edge_exact(T1, T2, axis_x2, sm1, sh1, sm2, sh2))


def right_edge(nd):
    if nd["type"] == "leaf": return [nd["tile"]]
    if nd["type"] == "splitX": return right_edge(nd["right"])
    return right_edge(nd["bot"]) + right_edge(nd["top"])


def left_edge(nd):
    if nd["type"] == "leaf": return [nd["tile"]]
    if nd["type"] == "splitX": return left_edge(nd["left"])
    return left_edge(nd["bot"]) + left_edge(nd["top"])


def top_edge(nd):
    if nd["type"] == "leaf": return [nd["tile"]]
    if nd["type"] == "splitX": return top_edge(nd["left"]) + top_edge(nd["right"])
    return top_edge(nd["top"])


def bot_edge(nd):
    if nd["type"] == "leaf": return [nd["tile"]]
    if nd["type"] == "splitX": return bot_edge(nd["left"]) + bot_edge(nd["right"])
    return bot_edge(nd["bot"])


def check_strip_exact(ls, rs, axis_x2: bool, lo: int, hi: int) -> bool:
    i = j = 0; cur = lo
    while i < len(ls) and j < len(rs):
        T1, T2 = ls[i], rs[j]
        h1 = (T1["x3c"] + T1["hw3"]) if axis_x2 else (T1["x2c"] + T1["hw2"])
        h2 = (T2["x3c"] + T2["hw3"]) if axis_x2 else (T2["x2c"] + T2["hw2"])
        nxt = min(h1, h2)
        if not (cur < nxt and check_subseg_exact(T1, T2, axis_x2, cur, nxt)):
            return False
        cur = nxt
        if h1 == h2: i += 1; j += 1
        elif h1 < h2: i += 1
        else: j += 1
    return i == len(ls) and j == len(rs) and cur == hi


def build_sheet_tree_hyb(kind, ns, z0_np, x2_lo, x2_hi, x3_lo, x3_hi, d=0, md=14, leaf_bud=None, force_split=False):
    if leaf_bud is None: leaf_bud = [2048]
    if leaf_bud[0] <= 0: return None, "leaf_bud"
    x2c_f, x3c_f = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    hw2_f, hw3_f = (x2_hi - x2_lo) / 2, (x3_hi - x3_lo) / 2
    x2c_i, hw2_i = P3.frac_exact_i80(x2c_f), P3.frac_exact_i80(hw2_f)
    x3c_i, hw3_i = P3.frac_exact_i80(x3c_f), P3.frac_exact_i80(hw3_f)
    z_cub_i, Y_lin_i, z_cub_np, zm, why_w = FT.build_witness_fast(z0_np, x2_lo, x2_hi, x3_lo, x3_hi)
    if not force_split and z_cub_i is not None:
        base_sc = [max(float(abs(zm[i])), 0.1) for i in range(7)]
        kk = {"genuine": 0, "collinear": 1, "realkite": 2, "sigma_fixed": 3}[kind]
        ok, rec, why = exact_check_tile_hyb_full(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kk, ns)
        if ok:
            leaf_bud[0] -= 1
            return dict(type="leaf", tile=rec, n_tiles=1, max_d=d), None
    else:
        why = why_w if z_cub_i is None else "force"
    if d >= md:
        return None, why
    dx, dy = x2_hi - x2_lo, x3_hi - x3_lo
    if dx >= 4 * dy: sx = True
    elif dy >= 4 * dx: sx = False
    elif z_cub_np is not None:
        ux = float(np.max(np.abs(z_cub_np[:, 3]) + np.abs(z_cub_np[:, 6]) + 0.25 * np.abs(z_cub_np[:, 1])))
        uy = float(np.max(np.abs(z_cub_np[:, 5]) + np.abs(z_cub_np[:, 9]) + 0.25 * np.abs(z_cub_np[:, 2])))
        sx = ux >= uy
    else:
        sx = dx >= dy
    if sx:
        xm = (x2_lo + x2_hi) / 2
        zL = FT.eval_zcub_np_pt(z_cub_np, -0.5, 0.0) if z_cub_np is not None else zm
        zR = FT.eval_zcub_np_pt(z_cub_np, 0.5, 0.0) if z_cub_np is not None else zm
        L, eL = build_sheet_tree_hyb(kind, ns, zL, x2_lo, xm, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if eL: return None, eL
        R, eR = build_sheet_tree_hyb(kind, ns, zR, xm, x2_hi, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if eR: return None, eR
        yLo_i, yHi_i = P3.frac_exact_i80(x3_lo), P3.frac_exact_i80(x3_hi)
        if not check_strip_exact(right_edge(L), left_edge(R), True, yLo_i, yHi_i):
            if d + 1 < md:
                L, eL = build_sheet_tree_hyb(kind, ns, zL, x2_lo, xm, x3_lo, x3_hi, d + 1, md, leaf_bud, force_split=(L["type"] == "leaf"))
                if eL: return None, eL
                R, eR = build_sheet_tree_hyb(kind, ns, zR, xm, x2_hi, x3_lo, x3_hi, d + 1, md, leaf_bud, force_split=(R["type"] == "leaf"))
                if eR: return None, eR
                if not check_strip_exact(right_edge(L), left_edge(R), True, yLo_i, yHi_i):
                    return None, "seamX"
            else:
                return None, "seamX"
        return dict(type="splitX", xMid=P3.frac_exact_i80(xm), left=L, right=R,
                    n_tiles=L["n_tiles"] + R["n_tiles"], max_d=max(L["max_d"], R["max_d"])), None
    else:
        ym = (x3_lo + x3_hi) / 2
        zB = FT.eval_zcub_np_pt(z_cub_np, 0.0, -0.5) if z_cub_np is not None else zm
        zU = FT.eval_zcub_np_pt(z_cub_np, 0.0, 0.5) if z_cub_np is not None else zm
        B, eB = build_sheet_tree_hyb(kind, ns, zB, x2_lo, x2_hi, x3_lo, ym, d + 1, md, leaf_bud)
        if eB: return None, eB
        U, eU = build_sheet_tree_hyb(kind, ns, zU, x2_lo, x2_hi, ym, x3_hi, d + 1, md, leaf_bud)
        if eU: return None, eU
        xLo_i, xHi_i = P3.frac_exact_i80(x2_lo), P3.frac_exact_i80(x2_hi)
        if not check_strip_exact(top_edge(B), bot_edge(U), False, xLo_i, xHi_i):
            if d + 1 < md:
                B, eB = build_sheet_tree_hyb(kind, ns, zB, x2_lo, x2_hi, x3_lo, ym, d + 1, md, leaf_bud, force_split=(B["type"] == "leaf"))
                if eB: return None, eB
                U, eU = build_sheet_tree_hyb(kind, ns, zU, x2_lo, x2_hi, ym, x3_hi, d + 1, md, leaf_bud, force_split=(U["type"] == "leaf"))
                if eU: return None, eU
                if not check_strip_exact(top_edge(B), bot_edge(U), False, xLo_i, xHi_i):
                    return None, "seamY"
            else:
                return None, "seamY"
        return dict(type="splitY", yMid=P3.frac_exact_i80(ym), bot=B, top=U,
                    n_tiles=B["n_tiles"] + U["n_tiles"], max_d=max(B["max_d"], U["max_d"])), None


# ---------- Pure-Init Lean 4.35 Formatting (Layer 0 shards + Layer 1 Tree) ----------
def fmt_c80(c):
    return f"⟨{c[0]}, {c[1]}⟩"


def fmt_c80_ascii(c):
    return f"{{ re := {c[0]}, im := {c[1]} }}"


def fmt_tm3_ascii(p):
    a, e = p
    fs = ", ".join(f"a{k} := {fmt_c80_ascii(a[k])}" for k in range(10))
    return f"{{ {fs}, e := {e} }}"


def fmt_lin2_ascii(L):
    return f"{{ a0 := {fmt_c80_ascii(L[0])}, a1 := {fmt_c80_ascii(L[1])}, a2 := {fmt_c80_ascii(L[2])} }}"


def fmt_row7_ascii(R):
    return "{ " + ", ".join(f"r{j} := {fmt_lin2_ascii(R[j])}" for j in range(7)) + " }"


def fmt_tile_ascii(T):
    z_s = "{ " + ", ".join(f"z{i} := {fmt_tm3_ascii(T['zCub'][i])}" for i in range(7)) + " }"
    y_s = ", ".join(f"Y{i} := {fmt_row7_ascii(T['Y'][i])}" for i in range(7))
    sc_s = ", ".join(f"sc{i} := {T['sc'][i]}" for i in range(7))
    return (f"{{ x2c := {T['x2c']}, hw2 := {T['hw2']}, x3c := {T['x3c']}, hw3 := {T['hw3']},\n"
            f"  zCub := {z_s},\n"
            f"  {y_s},\n"
            f"  rCert := {T['rCert']}, rTube := {T['rTube']},\n"
            f"  {sc_s}, killKind := {T['killKind']} }}")


def emit_cell_lean_shards(cid: int, box_strs, reg_trees, sym_trees, out_dir: pathlib.Path, tiles_per_shard: int = 12):
    """Emit Layer 0 (tiles_per_shard tiles/shard) + Layer 1 (zero-recheck Tree + Box + Seam module)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    x2_lo, x2_hi, x3_lo, x3_hi = [Fraction(s) for s in box_strs]
    xLo_i, xHi_i = P3.frac_exact_i80(x2_lo), P3.frac_exact_i80(x2_hi)
    yLo_i, yHi_i = P3.frac_exact_i80(x3_lo), P3.frac_exact_i80(x3_hi)

    # Flatten all leaves and assign global tile index -> (shard_idx, local_idx)
    all_tiles = []  # (tile_rec, need_sigma)
    def collect_tree(nd, ns):
        if nd["type"] == "leaf":
            idx = len(all_tiles)
            all_tiles.append((nd["tile"], ns))
            nd["gid"] = idx
        elif nd["type"] == "splitX":
            collect_tree(nd["left"], ns); collect_tree(nd["right"], ns)
        else:
            collect_tree(nd["bot"], ns); collect_tree(nd["top"], ns)

    for tr in reg_trees: collect_tree(tr, False)
    for tr in sym_trees: collect_tree(tr, True)

    n_tiles = len(all_tiles)
    n_shards = (n_tiles + tiles_per_shard - 1) // tiles_per_shard
    shard_mods = []
    gid_to_ref = {}  # gid -> (mod_name, tile_name, ok_thm, nz_thm_or_None)

    for s in range(n_shards):
        mod = f"HpureG354_C{cid:03d}_S{s:03d}"
        shard_mods.append(mod)
        lo = s * tiles_per_shard
        hi = min(n_tiles, lo + tiles_per_shard)
        lns = [
            "import HpureTM5Res_v2",
            "",
            f"namespace {mod}",
            "open HpureTM3ProtoV3 HpureTM5ResV2",
            "",
        ]
        for loc, gid in enumerate(range(lo, hi)):
            T, ns = all_tiles[gid]
            tname = f"t{loc}"
            ok_nm = f"t{loc}_ok"
            nz_nm = f"t{loc}_nz" if ns else None
            gid_to_ref[gid] = (mod, tname, ok_nm, nz_nm)
            lns.append(f"def {tname} : TileCert :=")
            lns.append(fmt_tile_ascii(T))
            lns.append(f"theorem {ok_nm} : checkTileHyb {tname} = true := by decide +kernel")
            if ns:
                lns.append(f"theorem {nz_nm} : checkD0D1Nz {tname} = true := by decide +kernel")
            lns.append("")
        lns.append(f"end {mod}")
        lns.append("")
        (out_dir / f"{mod}.lean").write_text("\n".join(lns), encoding="ascii")

    # Emit Layer 1 Tree module (imports ONLY HpureTM5Res_v2 + Layer-0 shards, ZERO checkTileHyb re-eval!)
    tree_mod = f"HpureG354_C{cid:03d}_Tree"
    tl = ["import HpureTM5Res_v2"] + [f"import {m}" for m in shard_mods] + [
        "",
        f"namespace {tree_mod}",
        "open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2",
        "",
        f"def xLo : Int := {xLo_i}",
        f"def xHi : Int := {xHi_i}",
        f"def yLo : Int := {yLo_i}",
        f"def yHi : Int := {yHi_i}",
        "",
    ]

    def fmt_tree_expr(nd):
        if nd["type"] == "leaf":
            m, tn, _, _ = gid_to_ref[nd["gid"]]
            return f"(SheetTree.leaf {m}.{tn})"
        if nd["type"] == "splitX":
            return f"(SheetTree.splitX ({nd['xMid']}) {fmt_tree_expr(nd['left'])} {fmt_tree_expr(nd['right'])})"
        return f"(SheetTree.splitY ({nd['yMid']}) {fmt_tree_expr(nd['bot'])} {fmt_tree_expr(nd['top'])})"

    def tree_leaf_thms(nd, ns):
        if nd["type"] == "leaf":
            m, _, ok_nm, nz_nm = gid_to_ref[nd["gid"]]
            return [f"{m}.{ok_nm}"] + ([f"{m}.{nz_nm}"] if ns else [])
        if nd["type"] == "splitX":
            return tree_leaf_thms(nd["left"], ns) + tree_leaf_thms(nd["right"], ns)
        return tree_leaf_thms(nd["bot"], ns) + tree_leaf_thms(nd["top"], ns)

    reg_names = []
    for idx, tr in enumerate(reg_trees):
        nm = f"reg_{idx}"
        reg_names.append(nm)
        tl.append(f"def {nm} : SheetTree := {fmt_tree_expr(tr)}")
        tl.append(f"theorem {nm}_box : {nm}.checkBox xLo xHi yLo yHi = true := by decide +kernel")
        tl.append(f"theorem {nm}_seams : checkSeamsFuel {nm} xLo xHi yLo yHi = true := by decide +kernel")
        thms = ", ".join(tree_leaf_thms(tr, False))
        tl.append(f"theorem {nm}_tiles : checkAllTilesHyb {nm} false = true := by")
        tl.append(f"  simp only [{nm}, checkAllTilesHyb, {thms}, Bool.not_false, Bool.true_or, Bool.and_self]")
        tl.append(f"theorem {nm}_cover : checkCoverFuelHyb {nm} xLo xHi yLo yHi false = true := by")
        tl.append(f"  simp only [checkCoverFuelHyb, {nm}_box, {nm}_tiles, {nm}_seams, Bool.and_self]")
        tl.append("")

    sym_names = []
    for idx, tr in enumerate(sym_trees):
        nm = f"sym_{idx}"
        sym_names.append(nm)
        tl.append(f"def {nm} : SheetTree := {fmt_tree_expr(tr)}")
        tl.append(f"theorem {nm}_box : {nm}.checkBox xLo xHi yLo yHi = true := by decide +kernel")
        tl.append(f"theorem {nm}_seams : checkSeamsFuel {nm} xLo xHi yLo yHi = true := by decide +kernel")
        thms = ", ".join(tree_leaf_thms(tr, True))
        tl.append(f"theorem {nm}_tiles : checkAllTilesHyb {nm} true = true := by")
        tl.append(f"  simp only [{nm}, checkAllTilesHyb, {thms}, Bool.not_true, Bool.false_or, Bool.and_self]")
        tl.append(f"theorem {nm}_cover : checkCoverFuelHyb {nm} xLo xHi yLo yHi true = true := by")
        tl.append(f"  simp only [checkCoverFuelHyb, {nm}_box, {nm}_tiles, {nm}_seams, Bool.and_self]")
        tl.append("")

    tl.append("def regSheets : List SheetTree := [" + ", ".join(reg_names) + "]")
    tl.append("def symSheets : List SheetTree := [" + ", ".join(sym_names) + "]")
    tl.append("")
    tl.append("theorem all_reg_cover : regSheets.all (fun tr => checkCoverFuelHyb tr xLo xHi yLo yHi false) = true := by")
    tl.append("  simp only [regSheets, List.all_cons, List.all_nil, Bool.and_true, " + ", ".join(f"{n}_cover" for n in reg_names) + "]")
    tl.append("theorem all_sym_cover : symSheets.all (fun tr => checkCoverFuelHyb tr xLo xHi yLo yHi true) = true := by")
    tl.append("  simp only [symSheets, List.all_cons, List.all_nil, Bool.and_true, " + ", ".join(f"{n}_cover" for n in sym_names) + "]")
    tl.append("")
    tl.append(f"end {tree_mod}")
    tl.append("")
    (out_dir / f"{tree_mod}.lean").write_text("\n".join(tl), encoding="ascii")
    (out_dir / "layer0_shards.list").write_text("\n".join(shard_mods) + "\n", encoding="ascii")
    (out_dir / "layer1_tree.list").write_text(tree_mod + "\n", encoding="ascii")
    return n_tiles, n_shards, tree_mod


def generate_one_cell(cid: int, out_root: pathlib.Path, tiles_per_shard: int = 12, resume: bool = True, leaf_budget: int = 2048):
    cell_dir = out_root / f"c{cid:03d}"
    meta_p = cell_dir / f"cell_c{cid:03d}_meta.json"
    if resume and meta_p.exists():
        old = json.loads(meta_p.read_text(encoding="ascii"))
        if old.get("status") == "OK":
            return old
    meta_all = {m["cid"]: m for m in json.loads((BASE / "hpure_giant354_bfs_meta_v1.json").read_text(encoding="ascii"))}
    npz = np.load(str(BASE / "hpure_giant354_bfs_seeds_v1.npz"))
    m = meta_all[cid]
    box_strs = m["box"]
    x2_lo, x2_hi, x3_lo, x3_hi = [Fraction(s) for s in box_strs]
    t0 = time.time()
    sheets = FT.build_sheets_np(npz[f"c{cid}"], x2_lo, x2_hi, x3_lo, x3_hi)
    reg_trees = []; sym_trees = []; fails = []; max_d = 0
    for k, kind, ns, z0 in sheets:
        tr, err = build_sheet_tree_hyb(kind, ns, z0, x2_lo, x2_hi, x3_lo, x3_hi, md=14, leaf_bud=[leaf_budget])
        if err:
            fails.append((k, kind, err))
        else:
            max_d = max(max_d, tr["max_d"])
            if ns: sym_trees.append(tr)
            else: reg_trees.append(tr)
    if fails:
        rec = dict(cid=cid, box=box_strs, status="FAIL", n_reg=len(reg_trees), n_sym=len(sym_trees),
                   n_fails=len(fails), fails=fails[:10], gen_s=round(time.time() - t0, 2))
        cell_dir.mkdir(parents=True, exist_ok=True)
        meta_p.write_text(json.dumps(rec, indent=2) + "\n", encoding="ascii")
        return rec
    n_tiles, n_shards, tree_mod = emit_cell_lean_shards(cid, box_strs, reg_trees, sym_trees, cell_dir, tiles_per_shard=tiles_per_shard)
    rec = dict(cid=cid, box=box_strs, status="OK", n_reg=len(reg_trees), n_sym=len(sym_trees),
               total_sheets=len(reg_trees) + 2 * len(sym_trees),
               n_tiles=n_tiles, n_shards=n_shards, tree_mod=tree_mod, max_d=max_d,
               gen_s=round(time.time() - t0, 2), est_lean_core_h=round(n_tiles * 3.05 / 3600.0, 3))
    meta_p.write_text(json.dumps(rec, indent=2) + "\n", encoding="ascii")
    return rec


def _pool_worker(args):
    cid, out_root_s, tps, resume, lbud = args
    return generate_one_cell(cid, pathlib.Path(out_root_s), tiles_per_shard=tps, resume=resume, leaf_budget=lbud)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cells", type=str, required=True, help="Comma-separated cell IDs, e.g. 94 or 25,94")
    ap.add_argument("--out-root", type=str, default=str(BASE / "giant354_hyb_cells"))
    ap.add_argument("--tiles-per-shard", type=int, default=12)
    ap.add_argument("--leaf-budget", type=int, default=2048)
    ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--no-resume", action="store_true")
    args = ap.parse_args()
    cids = [int(x.strip()) for x in args.cells.split(",") if x.strip()]
    out_root = pathlib.Path(args.out_root)
    if args.procs <= 1 or len(cids) == 1:
        for cid in cids:
            rec = generate_one_cell(cid, out_root, tiles_per_shard=args.tiles_per_shard,
                                    resume=not args.no_resume, leaf_budget=args.leaf_budget)
            print(json.dumps(rec), flush=True)
    else:
        jobs = [(cid, str(out_root), args.tiles_per_shard, not args.no_resume, args.leaf_budget) for cid in cids]
        with mp.Pool(processes=min(args.procs, len(cids))) as pool:
            for rec in pool.imap_unordered(_pool_worker, jobs):
                print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
