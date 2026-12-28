"""Numbers of one tile: Taylor polynomials of the solution and an approximate inverse matrix in double precision, rounded to integers at scale 2^80."""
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
from flint import acb, arb, ctx

os.environ["OPENBLAS_NUM_THREADS"] = "1"
ctx.dps = 40
BASE = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(0, str(BASE))

import cert_hpure_cell1924_route2_pilot_v2 as P2
import pilot20_dyadic_hpure_v1 as P1
import pilot20_dyadic_hpure_v3 as P3
import lean_exact_check_v3 as LX


# ---------- Ultra-fast numpy 10-monomial TM3 arithmetic (witness builder only!) ----------
# Monomial order: [1, u, v, u^2, uv, v^2, u^3, u^2 v, u v^2, v^3]
def np_tm3_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 = a
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 = b
    return np.array([
        a0 * b0,
        a0 * b1 + a1 * b0,
        a0 * b2 + a2 * b0,
        a0 * b3 + a1 * b1 + a3 * b0,
        a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0,
        a0 * b5 + a2 * b2 + a5 * b0,
        a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0,
        a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0,
        a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0,
        a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0,
    ], dtype=np.complex128)


def np_eval_F7_tm3(z: np.ndarray, x2: np.ndarray, x3: np.ndarray) -> np.ndarray:
    """Evaluate F7 in 10-monomial complex128 TM3. z has shape (7, 10)."""
    W2, W3, v02, v12, v03, v13, v23 = z[0], z[1], z[2], z[3], z[4], z[5], z[6]
    I_c = np.zeros(10, dtype=np.complex128); I_c[0] = 1j
    mI_c = np.zeros(10, dtype=np.complex128); mI_c[0] = -1j
    FOUR = np.zeros(10, dtype=np.complex128); FOUR[0] = 4.0
    ONE = np.zeros(10, dtype=np.complex128); ONE[0] = 1.0

    v02_2 = np_tm3_mul(v02, v02); v12_2 = np_tm3_mul(v12, v12)
    v03_2 = np_tm3_mul(v03, v03); v13_2 = np_tm3_mul(v13, v13)
    v23_2 = np_tm3_mul(v23, v23)
    a = np_tm3_mul(v02_2, v02); b = np_tm3_mul(v12_2, v12)
    c = np_tm3_mul(v03_2, v03); d = np_tm3_mul(v13_2, v13)
    e = np_tm3_mul(v23_2, v23)

    F0 = np_tm3_mul(v02_2, np_tm3_mul(I_c - x2, I_c - W2)) + FOUR
    F1 = np_tm3_mul(v12_2, np_tm3_mul(mI_c - x2, mI_c - W2)) + FOUR
    F2 = np_tm3_mul(v03_2, np_tm3_mul(I_c - x3, I_c - W3)) + FOUR
    F3 = np_tm3_mul(v13_2, np_tm3_mul(mI_c - x3, mI_c - W3)) + FOUR
    F4 = np_tm3_mul(v23_2, np_tm3_mul(x2 - x3, W2 - W3)) + FOUR

    A = W2 - W3 - x2 + x3
    iB = 1j * (np_tm3_mul(x3, W2) - np_tm3_mul(x2, W3))
    d0 = 0.5 * (A - iB); d1 = 0.5 * (A + iB)
    N = np_tm3_mul(d1, a) - np_tm3_mul(d0, b)
    F5 = np_tm3_mul(d1, a - c) - np_tm3_mul(d0, b - d)
    F6 = np_tm3_mul(iB, np_tm3_mul(a, d) - e) - np_tm3_mul(N, a + d - e - ONE)
    return np.stack([F0, F1, F2, F3, F4, F5, F6], axis=0)


def np_eval_J_lin(z: np.ndarray, x2: np.ndarray, x3: np.ndarray):
    """Evaluate J_F7 constant + linear (u, v) parts (shapes (7,7) x 3) in complex128."""
    # Evaluate J at 3 points: (0,0), (eps,0), (0,eps) via exact linear part (degree-1 truncation!)
    def mul1(p, q):
        return np.array([p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[0] * q[2] + p[2] * q[0]], dtype=np.complex128)
    W2, W3, v02, v12, v03, v13, v23 = [z[i, :3] for i in range(7)]
    x2l, x3l = x2[:3], x3[:3]
    I1 = np.array([1j, 0j, 0j]); mI1 = np.array([-1j, 0j, 0j]); O1 = np.array([1.0 + 0j, 0j, 0j])
    Ix2, mIx2 = I1 - x2l, mI1 - x2l
    Ix3, mIx3 = I1 - x3l, mI1 - x3l
    x23 = x2l - x3l
    L02 = mul1(Ix2, I1 - W2); L12 = mul1(mIx2, mI1 - W2)
    L03 = mul1(Ix3, I1 - W3); L13 = mul1(mIx3, mI1 - W3)
    L23 = mul1(x23, W2 - W3)
    v02_2 = mul1(v02, v02); v12_2 = mul1(v12, v12)
    v03_2 = mul1(v03, v03); v13_2 = mul1(v13, v13); v23_2 = mul1(v23, v23)
    a = mul1(v02_2, v02); b = mul1(v12_2, v12)
    c = mul1(v03_2, v03); d = mul1(v13_2, v13); e = mul1(v23_2, v23)
    A = W2 - W3 - x2l + x3l
    iB = 1j * (mul1(x3l, W2) - mul1(x2l, W3))
    d0 = 0.5 * (A - iB); d1 = 0.5 * (A + iB)
    N = mul1(d1, a) - mul1(d0, b)
    S = a + d - e - O1
    adme = mul1(a, d) - e
    dd12 = 0.5 * (O1 + 1j * x3l); dd02 = 0.5 * (O1 - 1j * x3l)
    dd13 = 0.5 * (-O1 - 1j * x2l); dd03 = 0.5 * (-O1 + 1j * x2l)
    dd102 = 1j * x3l; dd103 = -1j * x2l
    dN2 = mul1(dd12, a) - mul1(dd02, b); dN3 = mul1(dd13, a) - mul1(dd03, b)
    t02, t12, t03, t13, t23 = 3 * v02_2, 3 * v12_2, 3 * v03_2, 3 * v13_2, 3 * v23_2
    j40 = mul1(v23_2, x23)
    J = np.zeros((7, 7, 3), dtype=np.complex128)
    J[0, 0] = -mul1(v02_2, Ix2); J[0, 2] = mul1(2 * v02, L02)
    J[1, 0] = -mul1(v12_2, mIx2); J[1, 3] = mul1(2 * v12, L12)
    J[2, 1] = -mul1(v03_2, Ix3); J[2, 4] = mul1(2 * v03, L03)
    J[3, 1] = -mul1(v13_2, mIx3); J[3, 5] = mul1(2 * v13, L13)
    J[4, 0] = j40; J[4, 1] = -j40; J[4, 6] = mul1(2 * v23, L23)
    J[5, 0] = mul1(dd12, a - c) - mul1(dd02, b - d)
    J[5, 1] = mul1(dd13, a - c) - mul1(dd03, b - d)
    J[5, 2] = mul1(d1, t02); J[5, 3] = -mul1(d0, t12)
    J[5, 4] = -mul1(d1, t03); J[5, 5] = mul1(d0, t13)
    J[6, 0] = mul1(dd102, adme) - mul1(dN2, S)
    J[6, 1] = mul1(dd103, adme) - mul1(dN3, S)
    J[6, 2] = mul1(mul1(iB, d) - mul1(d1, S) - N, t02)
    J[6, 3] = mul1(mul1(d0, S), t12)
    J[6, 5] = mul1(mul1(iB, a) - N, t13)
    J[6, 6] = mul1(N - iB, t23)
    return J[:, :, 0], J[:, :, 1], J[:, :, 2]


def f64_to_i80(x: float) -> int:
    # Exact conversion of finite IEEE float64 to round(x * 2^80) via exact Fraction!
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    # x = int(m * 2^53) * 2^(e - 53); multiply by 2^80 => shift by e + 27!
    mi = int(round(m * (1 << 53)))
    sh = e + 27
    if sh >= 0:
        return mi << sh
    else:
        return (mi + (1 << (-sh - 1))) >> (-sh)


def c128_to_c80(z: complex):
    return (f64_to_i80(z.real), f64_to_i80(z.imag))


def build_witness_fast(z_seed_np: np.ndarray, x2_lo: Fraction, x2_hi: Fraction, x3_lo: Fraction, x3_hi: Fraction):
    """Build exact-format (z_cub_i, Y_lin_i, z_cub_np, z_mid_np) using fast complex128 TM3
    (with 1-step arb fallback only when float64 polish isn't tight enough)."""
    x2c_f, x3c_f = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    hw2_f, hw3_f = (x2_hi - x2_lo) / 2, (x3_hi - x3_lo) / 2
    x2c, x3c, hw2, hw3 = float(x2c_f), float(x3c_f), float(hw2_f), float(hw3_f)
    # Polish z_mid in complex128
    zm = z_seed_np.copy()
    ok_p = False
    for _ in range(12):
        F, J = P1.f7_j7_np(zm, x2c, x3c)
        try:
            dz = np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            return None, None, None, zm, "singJ"
        zm = zm - dz
        if np.max(np.abs(dz)) < 1e-13 * (1.0 + np.max(np.abs(zm))):
            ok_p = True; break
    if not ok_p:
        return None, None, None, zm, "polish"
    _, Jc = P1.f7_j7_np(zm, x2c, x3c)
    try:
        Y0 = np.linalg.inv(Jc)
    except np.linalg.LinAlgError:
        return None, None, None, zm, "singJ"
    x2_t = np.zeros(10, dtype=np.complex128); x2_t[0] = x2c; x2_t[1] = hw2
    x3_t = np.zeros(10, dtype=np.complex128); x3_t[0] = x3c; x3_t[2] = hw3
    z_cub = np.zeros((7, 10), dtype=np.complex128)
    z_cub[:, 0] = zm
    F0 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 1] = -(Y0 @ F0[:, 1]); z_cub[:, 2] = -(Y0 @ F0[:, 2])
    F1 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 3] = -(Y0 @ F1[:, 3]); z_cub[:, 4] = -(Y0 @ F1[:, 4]); z_cub[:, 5] = -(Y0 @ F1[:, 5])
    F2 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 6] = -(Y0 @ F2[:, 6]); z_cub[:, 7] = -(Y0 @ F2[:, 7])
    z_cub[:, 8] = -(Y0 @ F2[:, 8]); z_cub[:, 9] = -(Y0 @ F2[:, 9])
    _, J1, J2 = np_eval_J_lin(z_cub, x2_t, x3_t)
    Y1 = -(Y0 @ J1 @ Y0); Y2 = -(Y0 @ J2 @ Y0)
    z_cub_i = [([c128_to_c80(z_cub[i, m]) for m in range(10)], 0) for i in range(7)]
    Y_lin_i = [[(c128_to_c80(Y0[i, j]), c128_to_c80(Y1[i, j]), c128_to_c80(Y2[i, j])) for j in range(7)] for i in range(7)]
    return z_cub_i, Y_lin_i, z_cub, zm, "ok"


def exact_lean_check_tight(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kill_kind, need_sigma):
    """Bit-for-bit exact `HpureTM3Proto_v3` check with tight `r_tube = 2.3x` + joint `(yf, PF)` scaling.
    Returns `(True, rCert_i, rTube_i, sc_i, max_rho)` or `(False, 0, 0, None, reason)`."""
    if not (hw2_i > 0 and hw3_i > 0 and all(p[1] >= 0 for p in z_cub_i)):
        return False, 0, 0, None, "pos"
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    F = LX.evalF7_TM3(z_cub_i, x2_3, x3_3)
    yf_ubs = []
    for i in range(7):
        r = Y_lin_i[i]
        s = LX.tm3_add(LX.tm3_add(LX.tm3_mulLin(r[0], F[0]), LX.tm3_mulLin(r[1], F[1])),
            LX.tm3_add(LX.tm3_add(LX.tm3_mulLin(r[2], F[2]), LX.tm3_mulLin(r[3], F[3])),
            LX.tm3_add(LX.tm3_mulLin(r[4], F[4]), LX.tm3_add(LX.tm3_mulLin(r[5], F[5]), LX.tm3_mulLin(r[6], F[6])))))
        yf_ubs.append(LX.tm3_absUb(s))

    def try_sc(sc_cur):
        alpha_i = max(LX.ce(yf_ubs[i] * LX.SC, sc_cur[i]) for i in range(7))
        for mult_num in (23, 32, 55):
            r_tube_i = max((alpha_i * mult_num) // 10 + (1 << 24), 1 << 28)
            uTube = [LX.tm3_toTM2(z_cub_i[i], LX.fl(r_tube_i * sc_cur[i], LX.SC)) for i in range(7)]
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
                    M[i, c] = u_qc / float(LX.SC) + 1e-18
                    rho_n += LX.ce(u_qc * sc_cur[c], sc_cur[i])
                if 100 * rho_n >= 60 * LX.SC:
                    bad = True
                rho_nums.append(rho_n)
            if bad:
                if mult_num == 23:
                    return False, 0, 0, f"lean_rho={max(rho_nums)/LX.SC:.3f}", M
                continue
            r_cert_req = 1 << 22
            for i in range(7):
                denom = LX.SC - rho_nums[i]
                rc_lo_need = LX.ce((yf_ubs[i] + 2) * LX.SC, denom) + 4
                r_cert_req = max(r_cert_req, LX.ce((rc_lo_need + 2) * LX.SC, sc_cur[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok_k = True
            for i in range(7):
                rtI = LX.fl(r_tube_i * sc_cur[i], LX.SC)
                rcLoI = LX.fl(r_cert_i * sc_cur[i], LX.SC)
                rcI = LX.ce(r_cert_i * sc_cur[i], LX.SC)
                if not (10 < rtI and 0 < rcLoI and 100 * rcI < 70 * rtI and
                        100 * rho_nums[i] < 60 * LX.SC and
                        100 * (yf_ubs[i] + LX.ce(rho_nums[i] * rtI, LX.SC)) < 85 * rtI and
                        yf_ubs[i] + LX.ce(rho_nums[i] * rcLoI, LX.SC) < rcLoI):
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
                uCert = [LX.tm3_toTM2(z_cub_i[i], LX.ce(r_cert_i * sc_cur[i], LX.SC)) for i in range(7)]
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
            else:
                ok0, rc0, rt0, inf0 = LX.exact_lean_check_and_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, sc_cur, kill_kind, need_sigma)
                if not ok0:
                    return False, 0, 0, str(inf0), None
                return True, rc0, rt0, str(inf0), None
            return True, r_cert_i, r_tube_i, f"ok_{max(rho_nums)/LX.SC:.3f}", None
        return False, 0, 0, "kraw", None

    sc_base = [max(1, f64_to_i80(s)) for s in base_sc]
    ok, rc, rt, inf, M = try_sc(sc_base)
    if ok:
        return True, rc, rt, sc_base, inf
    if M is not None:
        v = np.array(base_sc, dtype=np.float64)
        yf_f = np.array([float(y) / float(LX.SC) for y in yf_ubs], dtype=np.float64)
        yn = float(np.linalg.norm(yf_f)) + 1e-30
        for _ in range(10):
            v = M @ v + 0.5 * yf_f * (float(np.linalg.norm(v)) / yn)
            nrm = float(np.linalg.norm(v))
            if nrm > 0:
                v = v / nrm
        med = float(np.median(v))
        v = np.clip(v, med * 1e-3, med * 1e3)
        sc_pf = [max(1, f64_to_i80(float(s))) for s in v]
        ok2, rc2, rt2, inf2, _ = try_sc(sc_pf)
        if ok2:
            return True, rc2, rt2, sc_pf, f"pf_{inf2}"
        # Also try pure yf-balanced scaling!
        max_yf = max(yf_ubs) if max(yf_ubs) > 0 else 1
        sc_bal = [max(1, LX.fl(max(yf_ubs[i], max_yf // 50) * LX.SC, max_yf)) for i in range(7)]
        ok3, rc3, rt3, inf3, _ = try_sc(sc_bal)
        if ok3:
            return True, rc3, rt3, sc_bal, f"bal_{inf3}"
        return False, 0, 0, None, f"pf_{inf2}"
    return False, 0, 0, None, inf


def eval_zcub_np_pt(z_cub: np.ndarray, u: float, v: float) -> np.ndarray:
    u2, uv, v2 = u * u, u * v, v * v
    vec = np.array([1.0, u, v, u2, uv, v2, u2 * u, u2 * v, u * v2, v2 * v], dtype=np.complex128)
    return z_cub @ vec


def run_sheet_fast(kind, ns, z0_np, x2_lo, x2_hi, x3_lo, x3_hi, d=0, md=14, leaf_bud=None):
    if leaf_bud is None:
        leaf_bud = [2048]
    if leaf_bud[0] <= 0:
        return 0, d, "leaf_bud"
    x2c_f, x3c_f = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    hw2_f, hw3_f = (x2_hi - x2_lo) / 2, (x3_hi - x3_lo) / 2
    x2c_i, hw2_i = P3.frac_exact_i80(x2c_f), P3.frac_exact_i80(hw2_f)
    x3c_i, hw3_i = P3.frac_exact_i80(x3c_f), P3.frac_exact_i80(hw3_f)
    z_cub_i, Y_lin_i, z_cub_np, zm, why_w = build_witness_fast(z0_np, x2_lo, x2_hi, x3_lo, x3_hi)
    if z_cub_i is not None:
        base_sc = [max(float(abs(zm[i])), 0.1) for i in range(7)]
        kk = {"genuine": 0, "collinear": 1, "realkite": 2, "sigma_fixed": 3}[kind]
        ok, rc, rt, sc_u, inf = exact_lean_check_tight(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kk, ns)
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
        # Weight by 2nd+3rd order curvature in u vs v!
        ux = float(np.max(np.abs(z_cub_np[:, 3]) + np.abs(z_cub_np[:, 6]) + 0.25 * np.abs(z_cub_np[:, 1])))
        uy = float(np.max(np.abs(z_cub_np[:, 5]) + np.abs(z_cub_np[:, 9]) + 0.25 * np.abs(z_cub_np[:, 2])))
        sx = ux >= uy
    else:
        sx = dx >= dy
    if sx:
        xm = (x2_lo + x2_hi) / 2
        zL = eval_zcub_np_pt(z_cub_np, -0.5, 0.0) if z_cub_np is not None else zm
        zR = eval_zcub_np_pt(z_cub_np, 0.5, 0.0) if z_cub_np is not None else zm
        n1, d1, e1 = run_sheet_fast(kind, ns, zL, x2_lo, xm, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if e1: return 0, d1, e1
        n2, d2, e2 = run_sheet_fast(kind, ns, zR, xm, x2_hi, x3_lo, x3_hi, d + 1, md, leaf_bud)
        if e2: return 0, d2, e2
        return n1 + n2, max(d1, d2), None
    else:
        ym = (x3_lo + x3_hi) / 2
        zB = eval_zcub_np_pt(z_cub_np, 0.0, -0.5) if z_cub_np is not None else zm
        zU = eval_zcub_np_pt(z_cub_np, 0.0, 0.5) if z_cub_np is not None else zm
        n1, d1, e1 = run_sheet_fast(kind, ns, zB, x2_lo, x2_hi, x3_lo, ym, d + 1, md, leaf_bud)
        if e1: return 0, d1, e1
        n2, d2, e2 = run_sheet_fast(kind, ns, zU, x2_lo, x2_hi, ym, x3_hi, d + 1, md, leaf_bud)
        if e2: return 0, d2, e2
        return n1 + n2, max(d1, d2), None


def build_sheets_np(roots_np, x2_lo, x2_hi, x3_lo, x3_hi):
    x2_f, x3_f = float((x2_lo + x2_hi) / 2), float((x3_lo + x3_hi) / 2)
    used = set(); sheets = []
    for k in range(368):
        if k in used: continue
        z = roots_np[k]
        if abs(z[0] - x2_f) < 1e-10 and abs(z[1] - x3_f) < 1e-10:
            used.add(k); sheets.append((k, "collinear", False, z))
        elif abs(z[0] + x2_f) < 1e-10 and abs(z[1] + x3_f) < 1e-10:
            used.add(k); sheets.append((k, "realkite", False, z))
        else:
            sz = np.array([z[0].conjugate(), z[1].conjugate(), z[3].conjugate(), z[2].conjugate(),
                           z[5].conjugate(), z[4].conjugate(), z[6].conjugate()], dtype=np.complex128)
            if float(np.max(np.abs(sz - z))) < 1e-9:
                used.add(k); sheets.append((k, "sigma_fixed", False, z))
            else:
                bj = min((j for j in range(368) if j != k and j not in used),
                         key=lambda j: float(np.max(np.abs(sz - roots_np[j]))))
                used.add(k); used.add(bj); sheets.append((k, "genuine", True, z))
    return sheets


def _worker(job):
    label, cid, box_strs, roots_np = job
    x2_lo, x2_hi, x3_lo, x3_hi = [Fraction(s) for s in box_strs]
    t0 = time.time()
    sheets = build_sheets_np(roots_np, x2_lo, x2_hi, x3_lo, x3_hi)
    tot = 0; md = 0; fails = []; per_sh = []
    for k, kind, ns, z0 in sheets:
        n, d, err = run_sheet_fast(kind, ns, z0, x2_lo, x2_hi, x3_lo, x3_hi, md=14, leaf_bud=[2048])
        if err:
            fails.append((k, kind, err))
        else:
            tot += n; md = max(md, d); per_sh.append((n, k, kind))
    per_sh.sort(reverse=True)
    return dict(
        label=label, cid=cid, box=box_strs,
        indep_sheets=len(sheets), ok_sheets=len(sheets) - len(fails),
        indep_tiles=tot, max_d=md, n_fails=len(fails), fails=fails[:5],
        top5_sheets=per_sh[:5],
        wall_s=round(time.time() - t0, 2),
        proj_lean_core_h=round(tot * 3.2 / 3600.0, 3),
    )


def main():
    meta = {m["cid"]: m for m in json.loads((BASE / "hpure_giant354_bfs_meta_v1.json").read_text())}
    npz = np.load(str(BASE / "hpure_giant354_bfs_seeds_v1.npz"))
    picks = [
        ("S1_c25_c1924",   25),
        ("S1_c94_med",     94),
        ("S1_c276_smooth",276),
        ("S2_c229_med",   229),
        ("S2_c357_nsig4", 357),
        ("S3_c136_faceB", 136),
        ("S3_c356_med",   356),
        ("S3_c358_nsig4", 358),
    ]
    jobs = [(lb, cid, meta[cid]["box"], npz[f"c{cid}"]) for lb, cid in picks]
    out_p = BASE / "pilot_giant354_fast8_v1.jsonl"
    res = []
    with open(out_p, "w", encoding="ascii") as fout:
        with mp.Pool(processes=8) as pool:
            for r in pool.imap_unordered(_worker, jobs):
                res.append(r)
                fout.write(json.dumps(r) + "\n"); fout.flush()
                print(f"  {r['label']:16s} cid={r['cid']:3d} box={r['box']} ok={r['ok_sheets']:3d}/{r['indep_sheets']:3d} tiles={r['indep_tiles']:6d} max_d={r['max_d']:2d} lean={r['proj_lean_core_h']:.3f}h py={r['wall_s']:5.1f}s top3={r['top5_sheets'][:3]} fails={r['fails'][:2]}", flush=True)
    res.sort(key=lambda x: x["label"])
    (BASE / "pilot_giant354_fast8_v1.json").write_text(json.dumps(res, indent=2) + "\n", encoding="ascii")


if __name__ == "__main__":
    main()
