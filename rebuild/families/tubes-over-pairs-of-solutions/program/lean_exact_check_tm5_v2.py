"""Exact twin of the Lean test HpureTM5Res_v2 of one tile."""
#!/usr/bin/env python3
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

SC = LX.SC
fl = LX.fl
ce = LX.ce
def norm1(c): return abs(c[0]) + abs(c[1])

# Exact monomial table matching HpureTM5Res_v2.lean
MONS5 = [(d - b, b) for d in range(6) for b in range(d + 1)]
IDX5 = {m: k for k, m in enumerate(MONS5)}
MUL55 = [[] for _ in range(21)]
MUL53 = [[] for _ in range(21)]
MUL33 = [[] for _ in range(21)]
MULLIN5 = [[] for _ in range(21)]
for i, (ai, bi) in enumerate(MONS5):
    for j, (aj, bj) in enumerate(MONS5):
        if ai + bi + aj + bj <= 5:
            k = IDX5[(ai + aj, bi + bj)]
            MUL55[k].append((i, j))
            if j < 10:
                MUL53[k].append((i, j))
            if i < 10 and j < 10:
                MUL33[k].append((i, j))
            if i < 3:
                MULLIN5[k].append((i, j))


def tm5_of_tm3(p):
    return (p[0] + [(0, 0)] * 11, p[1])


def tm5_rads(p):
    a = p[0]
    r1 = norm1(a[1]) + norm1(a[2])
    r2 = norm1(a[3]) + norm1(a[4]) + norm1(a[5])
    r3 = norm1(a[6]) + norm1(a[7]) + norm1(a[8]) + norm1(a[9])
    r4 = norm1(a[10]) + norm1(a[11]) + norm1(a[12]) + norm1(a[13]) + norm1(a[14])
    r5 = norm1(a[15]) + norm1(a[16]) + norm1(a[17]) + norm1(a[18]) + norm1(a[19]) + norm1(a[20])
    return r1, r2, r3, r4, r5


def tm5_absUb(p):
    r1, r2, r3, r4, r5 = tm5_rads(p)
    return norm1(p[0][0]) + r1 + r2 + r3 + r4 + r5 + p[1]


def tm5_add(p, q):
    pa, qa = p[0], q[0]
    return ([(pa[k][0] + qa[k][0], pa[k][1] + qa[k][1]) for k in range(21)], p[1] + q[1])


def tm5_sub(p, q):
    pa, qa = p[0], q[0]
    return ([(pa[k][0] - qa[k][0], pa[k][1] - qa[k][1]) for k in range(21)], p[1] + q[1])


def tm5_muli(p):
    return ([(-c[1], c[0]) for c in p[0]], p[1])


def tm5_half(p):
    return ([(fl(c[0], 2), fl(c[1], 2)) for c in p[0]], ce(p[1], 2) + 21)


def tm5_addC(p, c):
    a = list(p[0])
    a[0] = (a[0][0] + c[0], a[0][1] + c[1])
    return (a, p[1])


def tm5_mul33(p, q):
    pa, qa = p[0], q[0]
    cs = []
    for terms in MUL33:
        sr = 0; si = 0
        for i, j in terms:
            xr, xi = pa[i]; yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(pa[1]) + norm1(pa[2])
    r2p = norm1(pa[3]) + norm1(pa[4]) + norm1(pa[5])
    r3p = norm1(pa[6]) + norm1(pa[7]) + norm1(pa[8]) + norm1(pa[9])
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    err = r3p * r3q + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def tm5_mul53(p, q):
    pa, qa = p[0], q[0]
    cs = []
    for terms in MUL53:
        sr = 0; si = 0
        for i, j in terms:
            xr, xi = pa[i]; yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    tail = r3p * r3q + r4p * (r2q + r3q) + r5p * (r1q + r2q + r3q)
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def tm5_mul(p, q):
    pa, qa = p[0], q[0]
    cs = []
    for terms in MUL55:
        sr = 0; si = 0
        for i, j in terms:
            xr, xi = pa[i]; yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q, r2q, r3q, r4q, r5q = tm5_rads(q)
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q + r4q + r5q
    tail = (r1p * r5q + r2p * (r4q + r5q) + r3p * (r3q + r4q + r5q) +
            r4p * (r2q + r3q + r4q + r5q) + r5p * (r1q + r2q + r3q + r4q + r5q))
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)


def tm5_mulLin(L, q):
    qa = q[0]
    cs = []
    for terms in MULLIN5:
        sr = 0; si = 0
        for i, j in terms:
            xr, xi = L[i]; yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(L[1]) + norm1(L[2])
    rap = norm1(L[0]) + r1p
    r5q = norm1(qa[15]) + norm1(qa[16]) + norm1(qa[17]) + norm1(qa[18]) + norm1(qa[19]) + norm1(qa[20])
    err = r1p * r5q + rap * q[1]
    return (cs, ce(err, SC) + 42)


def evalF7_Hyb(z_cub_i, x2_3, x3_3):
    W2, W3, v02, v12, v03, v13, v23 = z_cub_i
    f0 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v02, v02), LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x2_3), LX.tm3_subFromC(LX.C_I, W2))), LX.C_FOUR)
    f1 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v12, v12), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x2_3), LX.tm3_subFromC(LX.C_NEGI, W2))), LX.C_FOUR)
    f2 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v03, v03), LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x3_3), LX.tm3_subFromC(LX.C_I, W3))), LX.C_FOUR)
    f3 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v13, v13), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x3_3), LX.tm3_subFromC(LX.C_NEGI, W3))), LX.C_FOUR)
    f4 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v23, v23), LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(W2, W3))), LX.C_FOUR)
    a = tm5_mul53(tm5_mul33(v02, v02), v02)
    b = tm5_mul53(tm5_mul33(v12, v12), v12)
    c = tm5_mul53(tm5_mul33(v03, v03), v03)
    d = tm5_mul53(tm5_mul33(v13, v13), v13)
    e = tm5_mul53(tm5_mul33(v23, v23), v23)
    A = tm5_of_tm3(LX.tm3_add(LX.tm3_sub(LX.tm3_sub(W2, W3), x2_3), x3_3))
    iB = tm5_muli(tm5_sub(tm5_mul33(x3_3, W2), tm5_mul33(x2_3, W3)))
    d0 = tm5_half(tm5_sub(A, iB))
    d1 = tm5_half(tm5_add(A, iB))
    N = tm5_sub(tm5_mul(d1, a), tm5_mul(d0, b))
    f5 = tm5_sub(tm5_mul(d1, tm5_sub(a, c)), tm5_mul(d0, tm5_sub(b, d)))
    f6 = tm5_sub(tm5_mul(iB, tm5_sub(tm5_mul(a, d), e)),
                 tm5_mul(N, tm5_addC(tm5_sub(tm5_add(a, d), e), (-SC, 0))))
    return f0, f1, f2, f3, f4, f5, f6


def rowDotF_Hyb(r, f0, f1, f2, f3, f4, f5, f6):
    s3 = LX.tm3_add(
        LX.tm3_add(LX.tm3_mulLin(r[0], f0), LX.tm3_mulLin(r[1], f1)),
        LX.tm3_add(LX.tm3_add(LX.tm3_mulLin(r[2], f2), LX.tm3_mulLin(r[3], f3)), LX.tm3_mulLin(r[4], f4)))
    s5 = tm5_add(tm5_of_tm3(s3), tm5_add(tm5_mulLin(r[5], f5), tm5_mulLin(r[6], f6)))
    return tm5_absUb(s5)


def exact_lean_check_hyb_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kill_kind, need_sigma):
    """Bit-for-bit exact `HpureTM5Res_v2.checkTileHyb` + `checkD0D1Nz` check & optimal `(rCert, rTube, sc)`!"""
    if not (hw2_i > 0 and hw3_i > 0 and all(p[1] >= 0 for p in z_cub_i)):
        return False, 0, 0, None, "pos"
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    f0, f1, f2, f3, f4, f5, f6 = evalF7_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [rowDotF_Hyb(Y_lin_i[i], f0, f1, f2, f3, f4, f5, f6) for i in range(7)]

    def try_sc(sc_cur):
        alpha_i = max(ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7))
        for mult_num in (23, 35, 60):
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
                if mult_num == 23:
                    return False, 0, 0, f"rho={max(rho_nums)/SC:.3f}", M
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
                    return False, 0, 0, "d0d1_nz", None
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
                if not (0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or p3im[1] < 0 or p2re[1] < 0 or p3re[1] < 0 or 0 < gap[0]):
                    return False, 0, 0, "mass_kill", None
            elif kill_kind == 1:
                rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
                Ls = [LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x2_3), LX.tm3_subFromC(LX.C_I, x2_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x2_3), LX.tm3_subFromC(LX.C_NEGI, x2_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x3_3), LX.tm3_subFromC(LX.C_I, x3_3)),
                      LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x3_3), LX.tm3_subFromC(LX.C_NEGI, x3_3)),
                      LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(x2_3, x3_3))]
                if not (LX.tm3_absUb(LX.tm3_sub(z_cub_i[0], x2_3)) < rts[0] and
                        LX.tm3_absUb(LX.tm3_sub(z_cub_i[1], x3_3)) < rts[1]):
                    return False, 0, 0, "col_W", None
                for idx, L in enumerate(Ls):
                    v0 = z_cub_i[2 + idx]; R = rts[2 + idx]
                    fUb = LX.tm3_absUb(LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v0, v0), L), LX.C_FOUR))
                    v0_2, l_2 = LX.tm3_toTM2(v0), LX.tm3_toTM2(L)
                    lUb = LX.tm2_absUb(l_2); lb = LX.tm2_absLb(LX.tm2_sc(2, LX.tm2_mul(v0_2, l_2)))
                    if not (0 < R and R < LX.tm2_absLb(v0_2) and 0 < lb and fUb * SC + ce(lUb * R, SC) * R < lb * R):
                        return False, 0, 0, f"col_v{idx}", None
            elif kill_kind == 2:
                rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
                if not (LX.tm3_absUb(LX.tm3_add(z_cub_i[0], x2_3)) < rts[0] and
                        LX.tm3_absUb(LX.tm3_add(z_cub_i[1], x3_3)) < rts[1]):
                    return False, 0, 0, "rk_W", None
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
                    return False, 0, 0, "rk_v", None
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
                    return False, 0, 0, "sig_fix", None
            return True, r_cert_i, r_tube_i, f"ok_{max(rho_nums)/SC:.3f}", None
        return False, 0, 0, "kraw", None

    sc_base = [max(1, FT.f64_to_i80(s)) for s in base_sc]
    ok, rc, rt, inf, M = try_sc(sc_base)
    if ok:
        return True, rc, rt, sc_base, inf
    if M is not None:
        v = np.array(base_sc, dtype=np.float64)
        for _ in range(10):
            v = M @ v
            nrm = float(np.linalg.norm(v))
            if nrm > 0:
                v /= nrm
        med = float(np.median(v))
        v = np.clip(v, med * 1e-3, med * 1e3)
        sc_pf = [max(1, FT.f64_to_i80(float(s))) for s in v]
        ok2, rc2, rt2, inf2, _ = try_sc(sc_pf)
        if ok2:
            return True, rc2, rt2, sc_pf, f"pf_{inf2}"
        return False, 0, 0, None, f"pf_{inf2}"
    return False, 0, 0, None, inf


def run_sheet_hyb(kind, ns, z0_np, x2_lo, x2_hi, x3_lo, x3_hi, d=0, md=14, leaf_bud=None):
    if leaf_bud is None:
        leaf_bud = [2048]
    if leaf_bud[0] <= 0:
        return 0, d, "leaf_bud"
    x2c_f, x3c_f = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    hw2_f, hw3_f = (x2_hi - x2_lo) / 2, (x3_hi - x3_lo) / 2
    x2c_i, hw2_i = P3.frac_exact_i80(x2c_f), P3.frac_exact_i80(hw2_f)
    x3c_i, hw3_i = P3.frac_exact_i80(x3c_f), P3.frac_exact_i80(hw3_f)
    z_cub_i, Y_lin_i, z_cub_np, zm, why_w = FT.build_witness_fast(z0_np, x2_lo, x2_hi, x3_lo, x3_hi)
    if z_cub_i is not None:
        base_sc = [max(float(abs(zm[i])), 0.1) for i in range(7)]
        kk = {"genuine": 0, "collinear": 1, "realkite": 2, "sigma_fixed": 3}[kind]
        ok, rc, rt, sc_u, inf = exact_lean_check_hyb_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kk, ns)
        if ok:
            leaf_bud[0] -= 1
            return 1, d, None
        why = inf
    else:
        why = why_w
    if d >= md:
        return 0, d, why
    dx, dy = x2_hi - x2_lo, x3_hi - x3_lo
    if dx >= 4 * dy:
        sx = True
    elif dy >= 4 * dx:
        sx = False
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
        n1, d1, e1 = run_sheet_hyb(kind, ns, zL, x2_lo, xm, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if e1: return 0, d1, e1
        n2, d2, e2 = run_sheet_hyb(kind, ns, zR, xm, x2_hi, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if e2: return 0, d2, e2
        return n1 + n2, max(d1, d2), None
    else:
        ym = (x3_lo + x3_hi) / 2
        zB = FT.eval_zcub_np_pt(z_cub_np, 0.0, -0.5) if z_cub_np is not None else zm
        zU = FT.eval_zcub_np_pt(z_cub_np, 0.0, 0.5) if z_cub_np is not None else zm
        n1, d1, e1 = run_sheet_hyb(kind, ns, zB, x2_lo, x2_hi, x3_lo, ym, d + 1, md, leaf_bud)
        if e1: return 0, d1, e1
        n2, d2, e2 = run_sheet_hyb(kind, ns, zU, x2_lo, x2_hi, ym, x3_hi, d + 1, md, leaf_bud)
        if e2: return 0, d2, e2
        return n1 + n2, max(d1, d2), None


def _worker(job):
    label, cid, box_strs, roots_np = job
    x2_lo, x2_hi, x3_lo, x3_hi = [Fraction(s) for s in box_strs]
    t0 = time.time()
    sheets = FT.build_sheets_np(roots_np, x2_lo, x2_hi, x3_lo, x3_hi)
    tot = 0; md = 0; fails = []; per_sh = []
    for k, kind, ns, z0 in sheets:
        n, d, err = run_sheet_hyb(kind, ns, z0, x2_lo, x2_hi, x3_lo, x3_hi, md=14, leaf_bud=[2048])
        if err:
            fails.append((k, kind, err))
        else:
            tot += n; md = max(md, d); per_sh.append((n, k, kind))
    per_sh.sort(reverse=True)
    # Use LIVE MEASURED 3.05 core-s/tile from HpureTM5Bench_v2!
    return dict(
        label=label, cid=cid, box=box_strs,
        indep_sheets=len(sheets), ok_sheets=len(sheets) - len(fails),
        indep_tiles=tot, max_d=md, n_fails=len(fails), fails=fails[:5],
        top3=per_sh[:3],
        wall_s=round(time.time() - t0, 2),
        proj_lean_core_h=round(tot * 3.05 / 3600.0, 3),
    )


def main():
    meta = {m["cid"]: m for m in json.loads((BASE / "hpure_giant354_bfs_meta_v1.json").read_text())}
    npz = np.load(str(BASE / "hpure_giant354_bfs_seeds_v1.npz"))
    picks = [
        ("S1_c25_c1924",   25),
        ("S1_c94_med",     94),
        ("S1_c276_dp",    276),
        ("S2_c229_med",   229),
        ("S2_c357_nsig4", 357),
        ("S3_c136_faceB", 136),
        ("S3_c356_med",   356),
        ("S3_c358_nsig4", 358),
    ]
    jobs = [(lb, cid, meta[cid]["box"], npz[f"c{cid}"]) for lb, cid in picks]
    out_p = BASE / "pilot_giant354_tm5hyb_v2.jsonl"
    res = []
    with open(out_p, "w", encoding="ascii") as fout:
        with mp.Pool(processes=8) as pool:
            for r in pool.imap_unordered(_worker, jobs):
                res.append(r)
                fout.write(json.dumps(r) + "\n"); fout.flush()
                print(f"  {r['label']:16s} cid={r['cid']:3d} ok={r['ok_sheets']:3d}/{r['indep_sheets']:3d} tiles={r['indep_tiles']:5d} max_d={r['max_d']:2d} lean={r['proj_lean_core_h']:.3f}h py={r['wall_s']:5.1f}s top3={r['top3']} fails={r['fails'][:2]}", flush=True)
    res.sort(key=lambda x: x["label"])
    (BASE / "pilot_giant354_tm5hyb_v2.json").write_text(json.dumps(res, indent=2) + "\n", encoding="ascii")


if __name__ == "__main__":
    main()
