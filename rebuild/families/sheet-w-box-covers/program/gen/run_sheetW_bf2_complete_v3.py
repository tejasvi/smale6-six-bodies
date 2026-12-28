import argparse, json, math, os, sys, time, warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
warnings.filterwarnings('ignore')
EPS = float(np.finfo(np.float64).eps)
R_ADD = 4.0 * EPS
R_MUL = 16.0 * EPS
R_TINY = 1e-300

def lean_cAbsHi(z):
    a = np.abs(z.real)
    b = np.abs(z.imag)
    hi = np.maximum(a, b)
    lo = np.minimum(a, b)
    val = np.where(hi >= 2.0 * lo, hi + 0.25 * lo, (8.0 * hi + 5.0 * lo) / 9.0)
    return val * (1.0 + R_MUL) + R_TINY

def lean_cAbsLo(z):
    a = np.abs(z.real)
    b = np.abs(z.imag)
    hi = np.maximum(a, b)
    lo = np.minimum(a, b)
    v1 = hi
    v2 = (4.0 * hi + 3.0 * lo) / 5.0
    v3 = (12.0 * hi + 5.0 * lo) / 13.0
    return np.maximum(v1, np.maximum(v2, v3)) * (1.0 - R_MUL)

class TM2:
    __slots__ = ('c', 'rem')

    def __init__(self, c, rem):
        self.c = c
        self.rem = rem

def tm_const(val, N):
    c = np.zeros((10, N), dtype=np.complex128)
    c[0] = val
    return TM2(c, np.zeros(N, dtype=np.float64))

def tm_var(idx, mid, rad):
    N = len(mid)
    c = np.zeros((10, N), dtype=np.complex128)
    c[0] = mid
    c[idx] = rad
    return TM2(c, np.zeros(N, dtype=np.float64))

def tm_sc(a, s):
    s_abs = abs(s)
    c = a.c * s
    err = np.sum(lean_cAbsHi(a.c), axis=0) * s_abs * R_MUL + R_TINY
    return TM2(c, a.rem * s_abs * (1.0 + R_MUL) + err)

def tm_add(a, b):
    c = a.c + b.c
    err = np.sum(lean_cAbsHi(a.c) + lean_cAbsHi(b.c), axis=0) * R_ADD
    return TM2(c, (a.rem + b.rem) * (1.0 + R_ADD) + err)

def tm_sub(a, b):
    c = a.c - b.c
    err = np.sum(lean_cAbsHi(a.c) + lean_cAbsHi(b.c), axis=0) * R_ADD
    return TM2(c, (a.rem + b.rem) * (1.0 + R_ADD) + err)

def tm_neg(a):
    return TM2(-a.c, a.rem.copy())

def tm_mul(a, b):
    ac, bc = (a.c, b.c)
    N = ac.shape[1]
    c = np.empty((10, N), dtype=np.complex128)
    c[0] = ac[0] * bc[0]
    c[1] = ac[0] * bc[1] + ac[1] * bc[0]
    c[2] = ac[0] * bc[2] + ac[2] * bc[0]
    c[3] = ac[0] * bc[3] + ac[3] * bc[0]
    c[4] = ac[0] * bc[4] + ac[1] * bc[1] + ac[4] * bc[0]
    c[5] = ac[0] * bc[5] + ac[1] * bc[2] + ac[2] * bc[1] + ac[5] * bc[0]
    c[6] = ac[0] * bc[6] + ac[1] * bc[3] + ac[3] * bc[1] + ac[6] * bc[0]
    c[7] = ac[0] * bc[7] + ac[2] * bc[2] + ac[7] * bc[0]
    c[8] = ac[0] * bc[8] + ac[2] * bc[3] + ac[3] * bc[2] + ac[8] * bc[0]
    c[9] = ac[0] * bc[9] + ac[3] * bc[3] + ac[9] * bc[0]
    aa = lean_cAbsHi(ac)
    ba = lean_cAbsHi(bc)
    a0 = aa[0]
    a1 = aa[1] + aa[2] + aa[3]
    a2 = aa[4] + aa[5] + aa[6] + aa[7] + aa[8] + aa[9]
    sa = a0 + a1 + a2
    b0 = ba[0]
    b1 = ba[1] + ba[2] + ba[3]
    b2 = ba[4] + ba[5] + ba[6] + ba[7] + ba[8] + ba[9]
    sb = b0 + b1 + b2
    tail = a1 * b2 + a2 * b1 + a2 * b2
    rem = (tail + sa * b.rem + sb * a.rem + a.rem * b.rem + R_MUL * sa * sb) * (1.0 + R_MUL) + R_TINY
    return TM2(c, rem)

def tm_pow(a, k):
    if k == 0:
        return tm_const(1.0, len(a.rem))
    if k == 1:
        return a
    if k == 2:
        return tm_mul(a, a)
    if k == 3:
        return tm_mul(tm_mul(a, a), a)
    if k == 4:
        a2 = tm_mul(a, a)
        return tm_mul(a2, a2)
    if k == 5:
        a2 = tm_mul(a, a)
        return tm_mul(tm_mul(a2, a2), a)
    if k == 6:
        a2 = tm_mul(a, a)
        a3 = tm_mul(a2, a)
        return tm_mul(a3, a3)
    res = tm_const(1.0, len(a.rem))
    base = a
    while k > 0:
        if k & 1:
            res = tm_mul(res, base)
        k >>= 1
        if k:
            base = tm_mul(base, base)
    return res

def tm_hi(a):
    return (np.sum(lean_cAbsHi(a.c), axis=0) + a.rem) * (1.0 + R_MUL) + R_TINY

def tm_lo(a):
    non0 = np.sum(lean_cAbsHi(a.c[1:]), axis=0)
    return np.maximum(0.0, lean_cAbsLo(a.c[0]) - (non0 + a.rem) * (1.0 + R_MUL) - R_TINY)

def tm_nz(a):
    return tm_lo(a) > 0.0

def tm_re_lo(a):
    non0 = np.sum(lean_cAbsHi(a.c[1:]), axis=0)
    return a.c[0].real - (non0 + a.rem) * (1.0 + R_MUL) - R_TINY

def tm_re_hi(a):
    non0 = np.sum(lean_cAbsHi(a.c[1:]), axis=0)
    return a.c[0].real + (non0 + a.rem) * (1.0 + R_MUL) + R_TINY

def tm_im_lo(a):
    non0 = np.sum(lean_cAbsHi(a.c[1:]), axis=0)
    return a.c[0].imag - (non0 + a.rem) * (1.0 + R_MUL) - R_TINY

def tm_im_hi(a):
    non0 = np.sum(lean_cAbsHi(a.c[1:]), axis=0)
    return a.c[0].imag + (non0 + a.rem) * (1.0 + R_MUL) + R_TINY

def tm_mul_unit(u_scalar, a):
    return TM2(u_scalar * a.c, a.rem * (1.0 + R_MUL) + np.sum(lean_cAbsHi(a.c), axis=0) * R_MUL + R_TINY)

def m1_reality_kill(A, B):
    B_conj = TM2(np.conj(B.c), B.rem.copy())
    P = tm_mul(A, B_conj)
    return (tm_im_lo(P) > 0.0) | (tm_im_hi(P) < 0.0) | (tm_re_hi(P) < 0.0)

def fac_mod_kill(rq, hX12, D12, Q12_p, s36W2, hX13, P, D13, Q13, x24s38W4M4, hX23, D23, P23_p):
    a12_13_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12) ** 5 * tm_lo(Q12_p) ** 2
    a12_13_hi = tm_hi(rq) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12) ** 5 * tm_hi(Q12_p) ** 2
    a13_13_lo = tm_lo(s36W2) * tm_lo(hX13) ** 3 * tm_lo(P) ** 2 * tm_lo(D13) ** 5 * tm_lo(Q13) ** 2
    a13_13_hi = tm_hi(s36W2) * tm_hi(hX13) ** 3 * tm_hi(P) ** 2 * tm_hi(D13) ** 5 * tm_hi(Q13) ** 2
    x24_lo, x24_hi = (tm_lo(x24s38W4M4), tm_hi(x24s38W4M4))
    k23_lo = tm_lo(hX23) * tm_lo(D23) ** 5 * tm_lo(P23_p) ** 2
    k23_hi = tm_hi(hX23) * tm_hi(D23) ** 5 * tm_hi(P23_p) ** 2
    return (a12_13_lo > a13_13_hi) | (a13_13_lo > a12_13_hi) | (x24_lo * a12_13_lo > k23_hi) | (k23_lo > x24_hi * a12_13_hi) | (x24_lo * a13_13_lo > k23_hi) | (k23_lo > x24_hi * a13_13_hi)

def tm_root_quad(cs, z0, Y0):
    N = len(z0)
    deg = len(cs) - 1
    dcs = [tm_sc(cs[k], float(k)) for k in range(1, deg + 1)]
    d2his = [float(k * (k - 1)) * tm_hi(cs[k]) for k in range(2, deg + 1)]
    cc = TM2(np.zeros((10, N), dtype=np.complex128), np.zeros(N, dtype=np.float64))
    cc.c[0] = z0
    Y_tm = TM2(np.zeros((10, N), dtype=np.complex128), np.zeros(N, dtype=np.float64))
    Y_tm.c[0] = Y0
    for _ in range(2):
        val = cs[deg]
        for k in range(deg - 1, -1, -1):
            val = tm_add(cs[k], tm_mul(cc, val))
        step = tm_mul(Y_tm, val)
        cc = TM2(cc.c - step.c, np.zeros(N, dtype=np.float64))
    fcc = cs[deg]
    for k in range(deg - 1, -1, -1):
        fcc = tm_add(cs[k], tm_mul(cc, fcc))
    dfcc = dcs[-1]
    for k in range(len(dcs) - 2, -1, -1):
        dfcc = tm_add(dcs[k], tm_mul(cc, dfcc))
    one = tm_const(1.0, N)
    e1 = tm_hi(tm_sub(one, tm_mul(Y_tm, dfcc)))
    e2 = tm_hi(tm_mul(Y_tm, fcc))
    y_hi = lean_cAbsHi(Y0)
    cc_hi = tm_hi(cc)

    def eval_s2(X):
        s = np.zeros(N, dtype=np.float64)
        for h in reversed(d2his):
            s = (h + X * s) * (1.0 + R_MUL) + R_TINY
        return s
    R1 = 4.0 / 3.0 * e2 * (1.0 + R_MUL) + 1e-16
    lhs1 = (e1 + y_hi * R1 * eval_s2(cc_hi + R1)) * (1.0 + R_MUL)
    ok1 = (lhs1 <= 0.25) & np.isfinite(R1) & (R1 < 1000000.0)
    R2 = 2.0 * e2 * (1.0 + R_MUL) + 1e-16
    lhs2 = (e1 + y_hi * R2 * eval_s2(cc_hi + R2)) * (1.0 + R_MUL)
    ok2 = ~ok1 & (lhs2 <= 0.5) & np.isfinite(R2) & (R2 < 1000000.0)
    ok = ok1 | ok2
    R = np.where(ok1, R1, np.where(ok2, R2, 0.0))
    return (TM2(cc.c, R), ok)

def tm_inv_quad(a):
    N = len(a.rem)
    a0 = a.c[0]
    safe = np.abs(a0) > 1e-12
    z0 = np.where(safe, 1.0 / np.where(safe, a0, 1.0), 0.0)
    res, ok = tm_root_quad([tm_const(-1.0, N), a], z0, z0)
    return (res, ok & safe)

def tm_cbrt_quad(a):
    N = len(a.rem)
    a0 = a.c[0].real
    safe = a0 > 1e-12
    z0 = np.where(safe, np.cbrt(np.maximum(a0, 1e-12)), 1.0).astype(np.complex128)
    Y0 = np.where(safe, 1.0 / (3.0 * z0 * z0), 0.0)
    zero = tm_const(0.0, N)
    one = tm_const(1.0, N)
    res, ok = tm_root_quad([tm_neg(a), zero, zero, one], z0, Y0)
    return (res, ok & safe)
OM1 = np.exp(2j * np.pi / 3.0)
OM2 = OM1 * OM1

def solve_W_tm2(x2, s3, x2c, s3c):
    N = len(x2c)
    one = tm_const(1.0, N)
    x2_2 = tm_mul(x2, x2)
    x2_3 = tm_mul(x2_2, x2)
    s3_2 = tm_mul(s3, s3)
    s3_3 = tm_mul(s3_2, s3)
    s3_4 = tm_mul(s3_2, s3_2)
    s3_6 = tm_mul(s3_3, s3_3)
    a23 = tm_mul(x2_3, s3_6)
    c4 = tm_mul(a23, s3_6)
    t0 = tm_mul(a23, s3_3)
    c3 = tm_add(t0, t0)
    c2 = tm_add(tm_add(a23, s3_6), one)
    c1 = tm_add(s3_3, s3_3)
    b3c = s3c ** 3
    a23c = x2c ** 3 * s3c ** 6
    W0 = (-b3c + 1j) / (1.0 + b3c ** 2)
    for _ in range(14):
        f = 1.0 + 2 * b3c * W0 + (a23c + b3c ** 2 + 1) * W0 ** 2 + 2 * a23c * b3c * W0 ** 3 + a23c * b3c ** 2 * W0 ** 4
        fp = 2 * b3c + 2 * (a23c + b3c ** 2 + 1) * W0 + 6 * a23c * b3c * W0 ** 2 + 4 * a23c * b3c ** 2 * W0 ** 3
        W0 = W0 - np.where(np.abs(fp) > 1e-12, f / np.where(np.abs(fp) > 1e-12, fp, 1.0), 0.0)
    fp = 2 * b3c + 2 * (a23c + b3c ** 2 + 1) * W0 + 6 * a23c * b3c * W0 ** 2 + 4 * a23c * b3c ** 2 * W0 ** 3
    YW = np.where(np.abs(fp) > 1e-12, 1.0 / np.where(np.abs(fp) > 1e-12, fp, 1.0), 0.0)
    W, okW = tm_root_quad([one, c1, c2, c3, c4], W0, YW)
    return (W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23)

def eval_q0_disk_rig(W2, W4, M, M2, M3, M4, s33W, s32W2, s36W2, x3, x22s34, a23, hX12, hX13, hX23, msum, one_p_s32, P, P2, D12, rq, p3, u3x3_P, x24s38W4M4, p3_p, G1):
    N = len(P.rem)
    rq_hi = tm_hi(rq)
    M_lo = tm_lo(M)
    ratio = np.where(M_lo > 1e-06, rq_hi / np.maximum(M_lo, 1e-06), 1e+30)
    Q_rad = np.where(ratio < 0.12, np.cbrt(np.maximum(ratio, 0.0)) * (1.0 + R_MUL), 1e+30)
    cand = Q_rad < 0.48
    if not cand.any():
        return np.zeros(N, dtype=bool)
    one = tm_const(1.0, N)
    Q = TM2(np.zeros((10, N), dtype=np.complex128), np.where(cand, Q_rad, 0.0))
    Q2 = tm_mul(Q, Q)
    D13 = tm_sub(Q2, one)
    D23 = tm_sub(Q2, P2)
    r2_1_q2 = tm_mul(tm_mul(msum, s32W2), D12)
    r2_3p_q2 = tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q))
    r2_3_q2 = tm_mul(P2, r2_3p_q2)
    m13_q2 = tm_sub(tm_mul(hX12, r2_3_q2), tm_mul(x22s34, r2_1_q2))
    r2_b_q2 = tm_add(tm_mul(x3, D12), P2)
    m1b_q2 = tm_sub(tm_mul(hX12, r2_b_q2), tm_mul(x22s34, r2_1_q2))
    m3b_q2 = tm_sub(r2_b_q2, r2_3_q2)
    t33_0 = tm_mul(tm_mul(P2, M2), tm_mul(a23, W2))
    t33_q3 = tm_mul(M3, tm_sub(D23, tm_mul(P2, tm_mul(a23, W2))))
    r31_q3 = tm_neg(tm_mul(tm_mul(W2, hX12), tm_mul(M, tm_mul(P2, D23))))
    r2_b = tm_add(tm_mul(tm_mul(x3, D12), Q2), tm_mul(P2, D13))
    r2_1 = tm_mul(r2_1_q2, Q2)
    r2_3 = tm_mul(r2_3_q2, Q2)
    m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
    m3b_red = tm_sub(r2_b, r2_3)
    Q13_q2 = tm_add(tm_add(tm_mul(tm_mul(t33_0, D12), tm_sub(m1b_q2, tm_mul(hX12, m3b_q2))), tm_mul(Q, tm_sub(tm_mul(tm_mul(t33_q3, D12), m1b), tm_mul(r31_q3, m3b_red)))), tm_mul(tm_mul(P2, M2), tm_mul(D12, m13_q2)))
    r2_2p = tm_mul(tm_mul(msum, M2), D13)
    r2_3p = tm_mul(r2_3p_q2, Q2)
    m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
    M2hX13 = tm_mul(M2, hX13)
    c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
    t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
    Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(tm_mul(P2, M2), tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(tm_mul(c13_d12, D23), r2_3p))
    lhs_lo = tm_lo(s36W2) * tm_lo(hX13) ** 3 * tm_lo(P) ** 2 * tm_lo(D13) ** 5 * tm_lo(Q13_q2) ** 2
    rhs_hi = tm_hi(M) ** 2 * Q_rad ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12) ** 5 * tm_hi(Q12_p) ** 2
    k_13 = lhs_lo > rhs_hi
    C12_p_c = tm_neg(tm_mul(tm_mul(W2, hX12), rq))
    c12_p = tm_mul(C12_p_c, D13)
    c12_0 = tm_mul(c12_p, P2)
    c13_0 = tm_mul(c13_d12, D12)
    cT_0 = tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(D12, D13))
    cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
    diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
    m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, tm_mul(P2, r2_2p)))
    partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, tm_mul(P2, m23p)), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
    partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
    P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
    k23_lo = tm_lo(hX23) * tm_lo(D23) ** 5 * tm_lo(P23_p) ** 2
    k12_23_hi = tm_hi(x24s38W4M4) * rq_hi ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12) ** 5 * tm_hi(Q12_p) ** 2
    return cand & (k_13 | (k23_lo > k12_23_hi))

def eval_resT_rig(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, m12):
    s24_r22 = tm_mul(x22s34, r2_2)
    s24_r21 = tm_mul(x22s34, r2_1)
    u12_0 = tm_sub(s24_r22, tm_mul(hX13, r2_b))
    u12_1 = tm_sub(tm_mul(hX13, r2_3), s24_r22)
    u13_0 = tm_sub(tm_mul(hX12, r2_b), s24_r21)
    u13_1 = tm_sub(s24_r21, tm_mul(hX12, r2_3))
    A12 = tm_mul(tm_mul(M2, Q6), tm_mul(tm_pow(hX12, 3), tm_pow(D12, 3)))
    A13 = tm_mul(tm_mul(s36W2, P6), tm_mul(tm_pow(hX13, 3), tm_pow(D13, 3)))
    B12 = tm_mul(tm_mul(W4, M4), A12)
    B23 = tm_mul(hX23, tm_pow(D23, 3))
    v0 = tm_add(tm_mul(G1, u12_0), tm_mul(M2, m12))
    v1 = tm_sub(tm_mul(G1, u12_1), tm_mul(tm_mul(M2, p3), m12))
    a1 = tm_sub(tm_mul(A12, tm_mul(u12_1, u12_1)), tm_mul(A13, tm_mul(u13_1, u13_1)))
    b1 = tm_sc(tm_sub(tm_mul(A12, tm_mul(u12_0, u12_1)), tm_mul(A13, tm_mul(u13_0, u13_1))), 2.0)
    c1 = tm_sub(tm_mul(A12, tm_mul(u12_0, u12_0)), tm_mul(A13, tm_mul(u13_0, u13_0)))
    a2 = tm_sub(tm_mul(B12, tm_mul(u12_1, u12_1)), tm_mul(B23, tm_mul(v1, v1)))
    b2 = tm_sc(tm_sub(tm_mul(B12, tm_mul(u12_0, u12_1)), tm_mul(B23, tm_mul(v0, v1))), 2.0)
    c2 = tm_sub(tm_mul(B12, tm_mul(u12_0, u12_0)), tm_mul(B23, tm_mul(v0, v0)))
    ac = tm_sub(tm_mul(a1, c2), tm_mul(a2, c1))
    ab = tm_sub(tm_mul(a1, b2), tm_mul(a2, b1))
    bc = tm_sub(tm_mul(b1, c2), tm_mul(b2, c1))
    return tm_nz(tm_sub(tm_mul(ac, ac), tm_mul(ab, bc)))

def eval_T0_split_kill(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, T_rad=0.05):
    N = len(P2.rem)
    one = tm_const(1.0, N)
    s24_r22 = tm_mul(x22s34, r2_2)
    s24_r21 = tm_mul(x22s34, r2_1)
    u12_0 = tm_sub(s24_r22, tm_mul(hX13, r2_b))
    u12_1 = tm_sub(tm_mul(hX13, r2_3), s24_r22)
    u13_0 = tm_sub(tm_mul(hX12, r2_b), s24_r21)
    u13_1 = tm_sub(s24_r21, tm_mul(hX12, r2_3))
    A12 = tm_mul(tm_mul(M2, Q6), tm_mul(tm_pow(hX12, 3), tm_pow(D12, 3)))
    A13 = tm_mul(tm_mul(s36W2, P6), tm_mul(tm_pow(hX13, 3), tm_pow(D13, 3)))
    a1 = tm_sub(tm_mul(A12, tm_mul(u12_1, u12_1)), tm_mul(A13, tm_mul(u13_1, u13_1)))
    b1 = tm_sc(tm_sub(tm_mul(A12, tm_mul(u12_0, u12_1)), tm_mul(A13, tm_mul(u13_0, u13_1))), 2.0)
    c1 = tm_sub(tm_mul(A12, tm_mul(u12_0, u12_0)), tm_mul(A13, tm_mul(u13_0, u13_0)))
    ok_Tbig = tm_lo(a1) * T_rad ** 2 > tm_hi(b1) * T_rad + tm_hi(c1)
    if not ok_Tbig.any():
        return np.zeros(N, dtype=bool)
    T_d = TM2(np.zeros((10, N), dtype=np.complex128), np.where(ok_Tbig, T_rad, 0.0))
    B12 = tm_mul(tm_mul(W4, M4), A12)
    B23 = tm_mul(hX23, tm_pow(D23, 3))
    r1_rhs = tm_mul(x22s34, tm_sub(one, T_d))
    v_rhs = tm_mul(M2, tm_sub(one, tm_mul(p3, T_d)))
    p1 = tm_sub(tm_mul(A12, tm_mul(hX13, hX13)), tm_mul(A13, tm_mul(hX12, hX12)))
    q1 = tm_sc(tm_mul(A13, tm_mul(hX12, r1_rhs)), 2.0)
    r1 = tm_neg(tm_mul(A13, tm_mul(r1_rhs, r1_rhs)))
    p2 = tm_sub(B12, tm_mul(B23, tm_mul(G1, G1)))
    q2 = tm_neg(tm_sc(tm_mul(B23, tm_mul(G1, v_rhs)), 2.0))
    r2 = tm_neg(tm_mul(B23, tm_mul(v_rhs, v_rhs)))
    ac = tm_sub(tm_mul(p1, r2), tm_mul(p2, r1))
    ab = tm_sub(tm_mul(p1, q2), tm_mul(p2, q1))
    bc = tm_sub(tm_mul(q1, r2), tm_mul(q2, r1))
    return ok_Tbig & tm_nz(tm_sub(tm_mul(ac, ac), tm_mul(ab, bc)))

def eval_R13_S_kill(hX12, hX13, hX23, x22s34, M2, W2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, C12, c13_d12, t33):
    N = len(P2.rem)
    one = tm_const(1.0, N)
    c12 = tm_mul(C12, tm_mul(D13, D23))
    c13 = tm_mul(c13_d12, tm_mul(D12, D23))
    c23 = tm_mul(tm_mul(x22s34, P2), tm_mul(D12, D13))
    e1 = tm_add(c12, tm_mul(c23, G1))
    e2 = c13
    e3 = tm_mul(tm_mul(x22s34, t33), tm_mul(D12, D13))
    b3 = tm_neg(tm_mul(c23, M2))
    coeff_V = tm_sub(tm_mul(e1, hX13), tm_mul(e2, hX12))
    coeff_S = tm_sub(tm_mul(e2, x22s34), tm_mul(b3, hX13))
    rhs_S = tm_sub(tm_mul(e2, x22s34), tm_mul(e3, hX13))
    inv_cS, ok_cS = tm_inv_quad(coeff_S)
    if not ok_cS.any():
        return np.zeros(N, dtype=bool)
    s0 = tm_mul(rhs_S, inv_cS)
    s1 = tm_neg(tm_mul(coeff_V, inv_cS))
    v13_0 = tm_mul(x22s34, tm_sub(s0, one))
    v13_1 = tm_sub(tm_mul(x22s34, s1), hX12)
    u23_0 = tm_mul(M2, tm_sub(s0, p3))
    u23_1 = tm_add(G1, tm_mul(M2, s1))
    A12 = tm_mul(tm_mul(M2, Q6), tm_mul(tm_pow(hX12, 3), tm_pow(D12, 3)))
    A13 = tm_mul(tm_mul(s36W2, P6), tm_mul(tm_pow(hX13, 3), tm_pow(D13, 3)))
    B12 = tm_mul(tm_mul(W4, M4), A12)
    B23 = tm_mul(hX23, tm_pow(D23, 3))
    p1 = tm_sub(tm_mul(A12, tm_mul(hX13, hX13)), tm_mul(A13, tm_mul(v13_1, v13_1)))
    q1 = tm_neg(tm_sc(tm_mul(A13, tm_mul(v13_0, v13_1)), 2.0))
    r1 = tm_neg(tm_mul(A13, tm_mul(v13_0, v13_0)))
    p2 = tm_sub(B12, tm_mul(B23, tm_mul(u23_1, u23_1)))
    q2 = tm_neg(tm_sc(tm_mul(B23, tm_mul(u23_0, u23_1)), 2.0))
    r2 = tm_neg(tm_mul(B23, tm_mul(u23_0, u23_0)))
    ac = tm_sub(tm_mul(p1, r2), tm_mul(p2, r1))
    ab = tm_sub(tm_mul(p1, q2), tm_mul(p2, q1))
    bc = tm_sub(tm_mul(q1, r2), tm_mul(q2, r1))
    k_res = ok_cS & tm_nz(tm_sub(tm_mul(ac, ac), tm_mul(ab, bc)))
    pc, qc, rc = (p1.c[0], q1.c[0], r1.c[0])
    disc = np.sqrt(qc * qc - 4.0 * pc * rc + 0j)
    safe_p = np.where(np.abs(pc) > 1e-09, pc, 1.0)
    v1_c = (-qc + disc) / (2.0 * safe_p)
    v2_c = (-qc - disc) / (2.0 * safe_p)
    df1 = 2.0 * pc * v1_c + qc
    df2 = 2.0 * pc * v2_c + qc
    Y1 = np.where(np.abs(df1) > 1e-09, 1.0 / np.where(np.abs(df1) > 1e-09, df1, 1.0), 0.0)
    Y2 = np.where(np.abs(df2) > 1e-09, 1.0 / np.where(np.abs(df2) > 1e-09, df2, 1.0), 0.0)
    V1, ok1 = tm_root_quad([r1, q1, p1], v1_c, Y1)
    V2, ok2 = tm_root_quad([r1, q1, p1], v2_c, Y2)
    A_fac = tm_mul(tm_pow(hX12, 3), tm_pow(D12, 3))
    B_fac = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W2, P6))
    q2_v1 = tm_add(r2, tm_mul(V1, tm_add(q2, tm_mul(p2, V1))))
    q2_v2 = tm_add(r2, tm_mul(V2, tm_add(q2, tm_mul(p2, V2))))
    k_v1 = tm_nz(q2_v1) | m1_reality_kill(tm_mul(A_fac, tm_mul(V1, V1)), B_fac)
    k_v2 = tm_nz(q2_v2) | m1_reality_kill(tm_mul(A_fac, tm_mul(V2, V2)), B_fac)
    return k_res | ok_cS & tm_nz(p1) & ok1 & ok2 & tm_nz(tm_sub(V1, V2)) & k_v1 & k_v2

def skip_disk_p1(lo, hi, r=1.0 / 16.0):
    dx = np.maximum(np.abs(lo[:, 2] - 1.0), np.abs(hi[:, 2] - 1.0))
    dy = np.maximum(np.abs(lo[:, 3]), np.abs(hi[:, 3]))
    return dx * dx + dy * dy < r * r * 0.96

def skip_out_unit_P(lo, hi):
    px_lo = np.where((lo[:, 2] <= 0) & (hi[:, 2] >= 0), 0.0, np.minimum(np.abs(lo[:, 2]), np.abs(hi[:, 2])))
    py_lo = np.where((lo[:, 3] <= 0) & (hi[:, 3] >= 0), 0.0, np.minimum(np.abs(lo[:, 3]), np.abs(hi[:, 3])))
    return px_lo ** 2 + py_lo ** 2 > 1.0001

def eval_B1_R1(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Pc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rP = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    P = tm_var(3, Pc, rP.astype(complex))
    one = tm_const(1.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    s32W2 = tm_mul(s3_2, W2)
    s36W2 = tm_mul(s3_6, W2)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    D12 = tm_sub(P2, one)
    rq = tm_add(one, tm_mul(s33W, P3))
    p3_p = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), P)
    p3 = tm_mul(p3_p, P2)
    u3x3_P = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), tm_mul(s3_2, P))
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W4, M4))
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    q0_kill = okW & eval_q0_disk_rig(W2, W4, M, M2, M3, M4, s33W, s32W2, s36W2, s3_2, x22s34, a23, hX12, hX13, hX23, msum, one_p_s32, P, P2, D12, rq, p3, u3x3_P, x24s38W4M4, p3_p, G1)
    P3m1 = tm_sub(P3, one)
    b3c = s3c ** 3
    Mc = 1.0 + b3c * W0
    rhs_c = W0 * (Pc ** 3 - 1.0)
    dQc = rhs_c / (3.0 * Mc)
    for _ in range(10):
        f = Mc * (3 * dQc + 3 * b3c * dQc ** 2 + b3c ** 2 * dQc ** 3) - rhs_c
        fp = Mc * (3 + 6 * b3c * dQc + 3 * b3c ** 2 * dQc ** 2)
        dQc -= f / np.where(np.abs(fp) > 1e-12, fp, 1.0)
    YdQ = 1.0 / (Mc * (3 + 6 * b3c * dQc + 3 * b3c ** 2 * dQc ** 2))
    dQ, okdQ = tm_root_quad([tm_neg(tm_mul(W, P3m1)), tm_sc(M, 3.0), tm_sc(tm_mul(M, s3_3), 3.0), tm_mul(M, s3_6)], dQc, YdQ)
    Q0 = tm_add(one, tm_mul(s3_3, dQ))
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    C12_p_c = tm_neg(tm_mul(W2hX12, rq))
    C12_c = tm_mul(C12_p_c, P2)
    M2rq = tm_mul(M2, rq)
    P2M2 = tm_mul(P2, M2)
    P2M2p3 = tm_mul(P2M2, p3)
    diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
    R21_c = tm_mul(tm_mul(msum, s32W2), D12)
    msM2 = tm_mul(msum, M2)
    R23_0 = tm_sub(one_p_s32, u3x3_P)
    R23_q = tm_mul(a23, M3)
    s32D12 = tm_mul(s3_2, D12)
    hX12_3_D12_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12, 5))
    K12_13_fac = tm_mul(tm_mul(rq, rq), hX12_3_D12_5)
    K13_13_fac = tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2)
    all_ok = okW & okdQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_n = tm_mul(dQ, tm_add(Q, one))
            D13 = tm_mul(s3_3, D13_n)
            D23 = tm_sub(Q2, P2)
            r2_1 = tm_mul(R21_c, Q2)
            r2_2p = tm_mul(msM2, D13)
            r2_2 = tm_mul(P2, r2_2p)
            r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
            r2_3 = tm_mul(P2, r2_3p)
            r2_b = tm_add(tm_mul(s32D12, Q2), tm_mul(P2, D13))
            m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
            m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
            m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
            m3b_red = tm_sub(r2_b, r2_3)
            c13_d12_n = tm_mul(tm_add(tm_mul(tm_mul(W, P3), Q2), D13_n), M2hX13)
            t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
            Q12_pn = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, P), D23), tm_mul(tm_mul(a23, tm_mul(W3, P3)), D13)), r2_b)), tm_mul(P2M2, tm_mul(D13_n, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13_n), r2_2p))), tm_mul(tm_mul(c13_d12_n, D23), r2_3p))
            r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
            Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2M2, D12)), m13)))
            K12_13_n = tm_mul(K12_13_fac, tm_mul(Q12_pn, Q12_pn))
            K13_13_n = tm_mul(tm_mul(W2, tm_mul(tm_pow(hX13, 3), P2)), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
            c12_p = tm_mul(C12_p_c, D13_n)
            c12_0 = tm_mul(c12_p, P2)
            c13_0n = tm_mul(c13_d12_n, D12)
            cT_0n = tm_mul(tm_mul(x22s34, M2rq), tm_mul(D12, D13_n))
            cT22_n = tm_sub(tm_mul(cT_0n, r2_2p), tm_mul(c13_0n, r2_3p))
            diff13T_pn = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), W), tm_mul(P, D12))
            m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
            partM_n = tm_sub(tm_add(tm_add(tm_mul(c12_p, tm_mul(P2, m23p)), tm_mul(diff13T_pn, r2_1)), tm_mul(hX12, cT22_n)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0n, m1b))))
            partG_n = tm_add(tm_mul(diff13T_pn, r2_b), tm_mul(x22s34, cT22_n))
            P23_pn = tm_add(tm_mul(M2, partM_n), tm_mul(G1, partG_n))
            K12_23_n = tm_mul(x24s38W4M4, K12_13_n)
            K23_23_n = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_pn, P23_pn))
            K13_23_n = tm_mul(x24s38W4M4, K13_13_n)
            c12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(Q12_pn) ** 2
            c13_hi = tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(P) ** 2 * tm_hi(Q13) ** 2
            c23_lo = tm_lo(hX23) * tm_lo(P23_pn) ** 2
            c13_23_hi = tm_hi(x24s38W4M4) * c13_hi
            k_d13_tri = tm_nz(D13_n) & (c12_lo > 32.0 * c13_hi) & (c23_lo > 32.0 * c13_23_hi)
            r2_b_s2 = tm_add(tm_mul(D12, Q2), tm_mul(tm_mul(s3, P2), D13_n))
            m23_fac_s2 = tm_mul(s3, tm_sub(tm_sub(tm_mul(W3, P3), tm_mul(W, tm_add(tm_add(tm_const(2.0, N), s33W), tm_mul(tm_mul(x2_3, s3_3), tm_mul(W, M2))))), tm_mul(tm_mul(x2_2, s3_3), tm_mul(W4, rq))))
            r23_fac_s2 = tm_mul(s3, tm_add(D13_n, tm_mul(D12, tm_sub(tm_add(tm_sc(W, 2.0), s33W), tm_mul(tm_mul(M2, tm_mul(x2_2, s3_3)), W2)))))
            x22s32 = tm_mul(x2_2, s3_2)
            G1_s2 = tm_mul(tm_mul(x2, M2), W2hX12)
            p3p_s2 = tm_mul(tm_mul(x2_3, tm_mul(s3_4, s3_3)), tm_mul(W3, P))
            tA = tm_mul(tm_mul(P2M2, tm_mul(D13_n, m23p)), m23_fac_s2)
            tB = tm_mul(tm_mul(c13_d12_n, r2_3p), r23_fac_s2)
            tC = tm_mul(M2, tm_mul(tm_mul(tm_mul(x22s32, M2hX13), W), tm_mul(tm_mul(P, D12), r2_1)))
            tD = tm_mul(tm_mul(M2, hX12), tm_mul(tm_mul(tm_mul(x22s32, M2rq), tm_mul(D12, D13_n)), r2_2p))
            tE = tm_neg(tm_mul(tm_mul(M2, p3p_s2), tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0n, m1b))))
            tF = tm_mul(G1_s2, partG_n)
            tG = tm_neg(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, P), D23), tm_mul(tm_mul(a23, tm_mul(W3, P3)), D13)), r2_b_s2)))
            tH = tm_neg(tm_mul(x22s32, tm_mul(tm_mul(t33, D13_n), r2_2p)))
            Diff_s2 = tm_add(tm_add(tm_add(tA, tB), tm_add(tC, tD)), tm_add(tm_add(tE, tF), tm_add(tG, tH)))
            den12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12) ** 5
            den23_lo = tm_lo(hX23) * tm_lo(D23) ** 5
            ok_ds2 = (den12_lo > 1e-12) & (den23_lo > 1e-12)
            d13n_52 = tm_hi(D13_n) ** 2.5 * hi[:, 1] ** 5.5 * (1.0 + R_MUL)
            b12_hi = np.where(ok_ds2, np.sqrt(c13_hi / np.maximum(den12_lo, 1e-18)), 1e+30)
            b23_hi = np.where(ok_ds2, np.sqrt(c13_23_hi / np.maximum(den23_lo, 1e-18)), 1e+30)
            k_diff_s2 = ok_ds2 & (tm_lo(Diff_s2) > d13n_52 * (b12_hi + b23_hi) * (1.0 + R_MUL))
            killed = tm_nz(tm_sub(K12_13_n, K13_13_n)) | tm_nz(tm_sub(K12_23_n, K23_23_n)) | tm_nz(tm_sub(K13_23_n, K23_23_n)) | k_d13_tri | k_diff_s2
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23 = tm_sub(Q2, P2)
            r2_1 = tm_mul(R21_c, Q2)
            r2_2p = tm_mul(msM2, D13)
            r2_2 = tm_mul(P2, r2_2p)
            r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
            r2_3 = tm_mul(P2, r2_3p)
            r2_b = tm_add(tm_mul(s32D12, Q2), tm_mul(P2, D13))
            m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
            m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
            m23 = tm_mul(P2, m23p)
            m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
            m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
            m3b_red = tm_sub(r2_b, r2_3)
            c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            r32_d12 = tm_mul(c13_d12, D23)
            t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
            Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(P2M2, tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
            r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
            Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2M2, D12)), m13)))
            c12_p = tm_mul(C12_p_c, D13)
            c12_0 = tm_mul(c12_p, P2)
            c13_0 = tm_mul(c13_d12, D12)
            cT_0 = tm_mul(tm_mul(x22s34, M2rq), tm_mul(D12, D13))
            cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
            partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
            partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
            P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
            K12_13 = tm_mul(K12_13_fac, tm_mul(Q12_p, Q12_p))
            K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
            K12_23 = tm_mul(x24s38W4M4, K12_13)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
            K13_23 = tm_mul(x24s38W4M4, K13_13)
            killed = tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23)) | tm_nz(tm_sub(K13_23, K23_23))
        all_ok = all_ok & killed
    return q0_kill | all_ok

def eval_B2_MAIN(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Pc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rP = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    P = tm_var(3, Pc, rP.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    s32W2 = tm_mul(s3_2, W2)
    s36W2 = tm_mul(s3_6, W2)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    P6 = tm_mul(P3, P3)
    D12 = tm_sub(P2, one)
    rq = tm_add(one, tm_mul(s33W, P3))
    nrq = tm_neg(rq)
    p3_p = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), P)
    p3 = tm_mul(p3_p, P2)
    u3x3_P = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), tm_mul(s3_2, P))
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W4, M4))
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    q0_kill = okW & eval_q0_disk_rig(W2, W4, M, M2, M3, M4, s33W, s32W2, s36W2, s3_2, x22s34, a23, hX12, hX13, hX23, msum, one_p_s32, P, P2, D12, rq, p3, u3x3_P, x24s38W4M4, p3_p, G1)
    Mc = M.c[0]
    rqc = rq.c[0]
    q_c = (rqc / Mc) ** (1.0 / 3.0)
    YQ = np.where(np.abs(q_c) > 0.0001, 1.0 / (3.0 * Mc * q_c ** 2), 0.0)
    Q0, okQ = tm_root_quad([nrq, zero, zero, M], q_c, YQ)
    Q_list = [Q0, tm_mul_unit(OM1, Q0), tm_mul_unit(OM2, Q0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    C12_p_c = tm_neg(tm_mul(W2hX12, rq))
    C12_c = tm_mul(C12_p_c, P2)
    M2rq = tm_mul(M2, rq)
    P2M2 = tm_mul(P2, M2)
    P2M2p3 = tm_mul(P2M2, p3)
    diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
    R21_c = tm_mul(tm_mul(msum, s32W2), D12)
    msM2 = tm_mul(msum, M2)
    R23_0 = tm_sub(one_p_s32, u3x3_P)
    R23_q = tm_mul(a23, M3)
    s32D12 = tm_mul(s3_2, D12)
    hX12_3_D12_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12, 5))
    K12_13_fac = tm_mul(tm_mul(rq, rq), hX12_3_D12_5)
    K13_13_fac = tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2)
    W2P2 = tm_mul(W2, P2)
    all_ok = okW & okQ
    for b in range(3):
        Q = Q_list[b]
        Q2 = tm_mul(Q, Q)
        Q6 = tm_pow(Q2, 3)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(R21_c, Q2)
        r2_2p = tm_mul(msM2, D13)
        r2_2 = tm_mul(P2, r2_2p)
        r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
        r2_3 = tm_mul(P2, r2_3p)
        r2_b = tm_add(tm_mul(s32D12, Q2), tm_mul(P2, D13))
        m12 = tm_sub(tm_mul(hX12, r2_2), tm_mul(hX13, r2_1))
        m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
        m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
        m23 = tm_mul(P2, m23p)
        m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
        m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
        m3b_red = tm_sub(r2_b, r2_3)
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        r32_d12 = tm_mul(c13_d12, D23)
        t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
        Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(P2M2, tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
        r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
        Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2M2, D12)), m13)))
        c12_p = tm_mul(C12_p_c, D13)
        c12_0 = tm_mul(c12_p, P2)
        c13_0 = tm_mul(c13_d12, D12)
        cT_0 = tm_mul(tm_mul(x22s34, M2rq), tm_mul(D12, D13))
        cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
        partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
        partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
        P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
        Q12_sq = tm_mul(Q12_p, Q12_p)
        K12_13 = tm_mul(K12_13_fac, Q12_sq)
        K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
        K12_23 = tm_mul(x24s38W4M4, K12_13)
        K13_23 = tm_mul(x24s38W4M4, K13_13)
        K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
        c12 = tm_mul(c12_0, D23)
        c13 = tm_mul(c13_0, D23)
        c23 = tm_mul(tm_mul(x22s34, P2), tm_mul(D12, D13))
        T_num = tm_sub(tm_sub(tm_mul(tm_add(c12, tm_mul(c23, G1)), m2b), tm_mul(c13, m1b)), tm_mul(tm_mul(c23, M2), m12))
        A_m1 = tm_mul(hX12_3_D12_5, Q12_sq)
        B_m1 = tm_mul(W2P2, tm_mul(T_num, T_num))
        k_mod = fac_mod_kill(rq, hX12, D12, Q12_p, s36W2, hX13, P, D13, Q13, x24s38W4M4, hX23, D23, P23_p)
        k_basic = k_mod | tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23)) | tm_nz(tm_sub(K13_23, K23_23)) | m1_reality_kill(A_m1, B_m1)
        k_resT = eval_resT_rig(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, m12)
        k_T0 = eval_T0_split_kill(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, T_rad=0.05)
        all_ok = all_ok & (k_basic | k_resT | k_T0)
    return q0_kill | all_ok

def eval_B3_P1(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    epc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rep = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    ep = tm_var(3, epc, rep.astype(complex))
    one = tm_const(1.0, N)
    out = tm_lo(ep) > 1.0 / 16.0 + 0.0001
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    s32W2 = tm_mul(s3_2, W2)
    s36W2 = tm_mul(s3_6, W2)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    P = tm_add(one, ep)
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    D12_e = tm_add(tm_const(2.0, N), ep)
    D12 = tm_mul(ep, D12_e)
    P3m1_e = tm_add(tm_const(3.0, N), tm_mul(ep, tm_add(tm_const(3.0, N), ep)))
    rq = tm_add(one, tm_mul(s33W, P3))
    p3_p = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), P)
    p3 = tm_mul(p3_p, P2)
    u3x3_P = tm_mul(tm_mul(a23, tm_mul(s3_3, W3)), tm_mul(s3_2, P))
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W4, M4))
    b3c = s3c ** 3
    Mc = 1.0 + b3c * W0
    p3m1_ec = 3.0 + 3.0 * epc + epc ** 2
    dq_c = W0 * p3m1_ec / (3.0 * Mc)
    for _ in range(10):
        f = Mc * (3 * dq_c + 3 * epc * b3c * dq_c ** 2 + epc ** 2 * b3c ** 2 * dq_c ** 3) - W0 * p3m1_ec
        fp = Mc * (3 + 6 * epc * b3c * dq_c + 3 * epc ** 2 * b3c ** 2 * dq_c ** 2)
        dq_c -= f / fp
    Ydq = 1.0 / (Mc * (3 + 6 * epc * b3c * dq_c + 3 * epc ** 2 * b3c ** 2 * dq_c ** 2))
    dq_e, okQ = tm_root_quad([tm_neg(tm_mul(W, P3m1_e)), tm_sc(M, 3.0), tm_sc(tm_mul(M, tm_mul(ep, s3_3)), 3.0), tm_mul(M, tm_mul(tm_mul(ep, ep), s3_6))], dq_c, Ydq)
    Q0 = tm_add(one, tm_mul(tm_mul(ep, s3_3), dq_e))
    all_ok = okW & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_es = tm_mul(dq_e, tm_add(Q, one))
            D13_e = tm_mul(s3_3, D13_es)
            D13 = tm_mul(ep, D13_e)
            D23_e = tm_sub(D13_e, D12_e)
            D23 = tm_mul(ep, D23_e)
            r21_e = tm_mul(tm_mul(msum, s32W2), tm_mul(D12_e, Q2))
            r22p_es = tm_mul(tm_mul(msum, M2), D13_es)
            r22p_e = tm_mul(s3_3, r22p_es)
            r23p = tm_mul(Q2, tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q)))
            r2b_e = tm_add(tm_mul(tm_mul(s3_2, D12_e), Q2), tm_mul(P2, D13_e))
            dq2 = tm_mul(dq_e, dq_e)
            eps3 = tm_mul(ep, s3_3)
            q_cubic_tail = tm_mul(tm_mul(M, tm_mul(s3_3, dq2)), tm_mul(tm_add(tm_const(3.0, N), tm_mul(eps3, dq_e)), tm_add(tm_const(2.0, N), tm_mul(eps3, dq_e))))
            WD12_m_MD13_e = tm_sc(tm_add(tm_sub(tm_mul(W, tm_sub(tm_const(-3.0, N), tm_sc(ep, 2.0))), tm_mul(tm_mul(W, P3m1_e), tm_mul(s3_3, dq_e))), q_cubic_tail), 1.0 / 3.0)
            comb_e2s3 = tm_mul(Q2, tm_sub(WD12_m_MD13_e, tm_mul(tm_mul(W, P3m1_e), D23_e)))
            t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
            Q12_e2s3 = tm_add(tm_add(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, P), D23_e), tm_mul(tm_mul(a23, tm_mul(W3, P3)), D13_e)), r2b_e)), tm_mul(tm_mul(M2hX13, comb_e2s3), r23p)), tm_add(tm_mul(tm_mul(P2, M2), tm_mul(x22s34, tm_mul(D13_es, r22p_e))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13_es), r22p_e))))
            r31_d13_e = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(P2, D23_e))), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12_e)))
            m1b_e = tm_sub(tm_mul(hX12, r2b_e), tm_mul(x22s34, r21_e))
            brack_e = tm_add(tm_add(tm_mul(tm_mul(W2, tm_add(one, tm_mul(a23, M2))), tm_mul(D12_e, D12_e)), tm_mul(tm_mul(W2, P2), tm_mul(s3_3, WD12_m_MD13_e))), tm_neg(tm_mul(tm_mul(W2, tm_mul(s33W, P3m1_e)), tm_mul(P2, D23_e))))
            Q13_e2 = tm_add(tm_sub(tm_sub(tm_mul(tm_mul(t33, D12_e), m1b_e), tm_mul(r31_d13_e, r2b_e)), tm_mul(tm_mul(P2, M2), tm_mul(D12_e, tm_mul(x22s34, r21_e)))), tm_mul(tm_mul(P2, r23p), tm_mul(hX12, brack_e)))
            K12_13_c = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12_e, 5), tm_mul(Q12_e2s3, Q12_e2s3)))
            K13_13_c = tm_mul(tm_mul(tm_mul(tm_mul(s3_3, tm_mul(s3_6, s3_6)), W2), tm_mul(tm_pow(hX13, 3), P2)), tm_mul(tm_pow(D13_es, 5), tm_mul(Q13_e2, Q13_e2)))
            killed = tm_nz(tm_sub(K12_13_c, K13_13_c))
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23 = tm_sub(Q2, P2)
            r21_e = tm_mul(tm_mul(msum, s32W2), tm_mul(D12_e, Q2))
            r2_2p = tm_mul(tm_mul(msum, M2), D13)
            r2_2 = tm_mul(P2, r2_2p)
            r2_3p = tm_mul(Q2, tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q)))
            r2_3 = tm_mul(P2, r2_3p)
            r2_b = tm_add(tm_mul(tm_mul(s3_2, D12), Q2), tm_mul(P2, D13))
            m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, tm_mul(ep, r21_e)))
            m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
            m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, tm_mul(ep, r21_e)))
            m3b_red = tm_sub(r2_b, r2_3)
            c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
            Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(tm_mul(P2, M2), tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(tm_mul(c13_d12, D23), r2_3p))
            r31_d13 = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(P2, D23))), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
            Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2, M2)), tm_mul(D12, m13))))
            K12_13 = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12, 5), tm_mul(Q12_p, Q12_p)))
            K13_13 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
            c12_p = tm_neg(tm_mul(tm_mul(W2hX12, rq), D13))
            c12_0 = tm_mul(c12_p, P2)
            c13_0 = tm_mul(c13_d12, D12)
            cT_0 = tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(D12, D13))
            cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
            diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
            m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
            partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, tm_mul(P2, m23p)), tm_mul(diff13T_p, tm_mul(ep, r21_e))), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
            partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
            P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
            K12_23 = tm_mul(x24s38W4M4, K12_13)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
            killed = tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23))
        all_ok = all_ok & killed
    return out | all_ok
X2_MIN = 0.875
X3_MIN = 0.875 ** 2
UR0 = -0.5
UI0 = math.sqrt(3.0) / 2.0

def prefilter_x7s7(max_depth=12):
    lo = np.array([[-0.502, 0.48]], dtype=float)
    hi = np.array([[-0.25, 0.87]], dtype=float)
    vlo, vhi = ([], [])
    for d in range(max_depth + 1):
        if len(lo) == 0:
            break
        N = len(lo)
        ur = tm_var(1, ((lo[:, 0] + hi[:, 0]) / 2).astype(complex), ((hi[:, 0] - lo[:, 0]) / 2).astype(complex))
        ui = tm_var(2, ((lo[:, 1] + hi[:, 1]) / 2).astype(complex), ((hi[:, 1] - lo[:, 1]) / 2).astype(complex))
        one = tm_const(1.0, N)
        u = tm_add(ur, tm_mul(tm_const(1j, N), ui))
        R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
        R2 = tm_mul(R, R)
        num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
        den_x2 = tm_sub(R2, ur)
        inv_den, ok1 = tm_inv_quad(den_x2)
        x2 = tm_mul(num_x2, inv_den)
        inv_num, ok2 = tm_inv_quad(num_x2)
        mu2 = tm_mul(den_x2, inv_num)
        u2 = tm_mul(u, u)
        inv_u2, ok3 = tm_inv_quad(u2)
        one_p = tm_add(one, tm_mul(mu2, u))
        mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
        mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
        mu2_3 = tm_pow(mu2, 3)
        out = ok1 & ((tm_re_hi(x2) < X2_MIN) | (tm_re_lo(x2) > 1.0) | (tm_re_lo(tm_sub(R, tm_mul(x2, x2))) > 0.0)) | ok1 & ok2 & ok3 & ((tm_re_hi(tm_sub(mu3_3_r, mu2_3)) < 0.0) | (tm_re_lo(tm_sub(mu3_3_r, tm_sc(mu2_3, (1.0 / X3_MIN) ** 3))) > 0.0) | (tm_re_hi(mu3_3_r) < 1.0))
        rem = ~out
        mu3, ok4 = tm_cbrt_quad(mu3_3_r)
        inv_mu3, ok5 = tm_inv_quad(mu3)
        good = ok1 & ok2 & ok3 & ok4 & ok5 & (mu3.rem < 0.001) & (hi[:, 0] - lo[:, 0] <= 0.025) & (hi[:, 1] - lo[:, 1] <= 0.025)
        ready = rem & (good | (d == max_depth))
        if ready.any():
            vlo.append(lo[ready])
            vhi.append(hi[ready])
        cont = rem & ~ready
        lo = lo[cont]
        hi = hi[cont]
        if len(lo) == 0:
            break
        w = hi - lo
        ax = np.argmax(w, axis=1)
        mid = (lo[np.arange(len(lo)), ax] + hi[np.arange(len(lo)), ax]) / 2.0
        lo1, hi1 = (lo.copy(), hi.copy())
        hi1[np.arange(len(lo)), ax] = mid
        lo2, hi2 = (lo.copy(), hi.copy())
        lo2[np.arange(len(lo)), ax] = mid
        lo = np.vstack([lo1, lo2])
        hi = np.vstack([hi1, hi2])
    return (np.vstack(vlo), np.vstack(vhi))

def eval_B4_X7S7(lo, hi, skip_omega_balls=None, invert_P=False):
    N = lo.shape[0]
    urc = (lo[:, 0] + hi[:, 0]) / 2
    rur = (hi[:, 0] - lo[:, 0]) / 2
    uic = (lo[:, 1] + hi[:, 1]) / 2
    rui = (hi[:, 1] - lo[:, 1]) / 2
    Zc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rZ = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    sk = np.zeros(N, dtype=bool)
    if skip_omega_balls:
        for cu, cv, pr, pi, rad_u, rad_p in skip_omega_balls:
            du = np.maximum(np.abs(lo[:, 0] - cu), np.abs(hi[:, 0] - cu)) ** 2 + np.maximum(np.abs(lo[:, 1] - cv), np.abs(hi[:, 1] - cv)) ** 2
            dp = np.maximum(np.abs(lo[:, 2] - pr), np.abs(hi[:, 2] - pr)) ** 2 + np.maximum(np.abs(lo[:, 3] - pi), np.abs(hi[:, 3] - pi)) ** 2
            sk |= (du <= (rad_u * 0.99) ** 2) & (dp <= (rad_p * 0.99) ** 2)
        if sk.all():
            return sk
    ur = tm_var(1, urc.astype(complex), rur.astype(complex))
    ui = tm_var(2, uic.astype(complex), rui.astype(complex))
    Zvar = tm_var(3, Zc, rZ.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    if invert_P:
        P, okPinv = tm_inv_quad(Zvar)
    else:
        P = Zvar
        okPinv = np.ones(N, dtype=bool)
    u = tm_add(ur, tm_mul(tm_const(1j, N), ui))
    R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
    R2 = tm_mul(R, R)
    num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
    den_x2 = tm_sub(R2, ur)
    inv_den, ok1 = tm_inv_quad(den_x2)
    x2 = tm_mul(num_x2, inv_den)
    inv_num, ok2 = tm_inv_quad(num_x2)
    mu2 = tm_mul(den_x2, inv_num)
    u2 = tm_mul(u, u)
    inv_u2, ok3 = tm_inv_quad(u2)
    one_p = tm_add(one, tm_mul(mu2, u))
    mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
    mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
    mu2_3 = tm_pow(mu2, 3)
    early_out = sk | ok1 & ((tm_re_hi(x2) < X2_MIN) | (tm_re_lo(x2) > 1.0) | (tm_re_lo(tm_sub(R, tm_mul(x2, x2))) > 0.0)) | ok1 & ok2 & ok3 & ((tm_re_hi(tm_sub(mu3_3_r, mu2_3)) < 0.0) | (tm_re_lo(tm_sub(mu3_3_r, tm_sc(mu2_3, (1.0 / X3_MIN) ** 3))) > 0.0) | (tm_re_hi(mu3_3_r) < 1.0))
    mu3, ok4 = tm_cbrt_quad(mu3_3_r)
    inv_mu3, ok5 = tm_inv_quad(mu3)
    x3 = tm_mul(mu2, inv_mu3)
    s33W = tm_mul(u, mu2)
    M = tm_add(one, s33W)
    M2 = tm_mul(M, M)
    M3 = tm_mul(M2, M)
    M4 = tm_mul(M2, M2)
    u3 = tm_mul(u2, u)
    u4 = tm_mul(u2, u2)
    mu2_2 = tm_mul(mu2, mu2)
    mu3_2 = tm_mul(mu3, mu3)
    s32W2 = tm_mul(u2, mu3_2)
    s36W2 = tm_mul(u2, mu2_2)
    W2 = tm_mul(u2, tm_mul(mu3_3_r, x2))
    W4 = tm_mul(W2, W2)
    inv_mu3_2 = tm_mul(inv_mu3, inv_mu3)
    a23 = tm_mul(inv_mu3_2, inv_mu3)
    x2s32 = inv_mu3
    x22s34 = inv_mu3_2
    hX12 = tm_sub(u2, one)
    hX13 = tm_sub(tm_mul(inv_mu3_2, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, x3)
    msum = tm_add(x2s32, one_p_s32)
    x24s38W4M4 = tm_mul(tm_mul(u4, tm_mul(mu3_2, tm_mul(x2, x2))), M4)
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    P6 = tm_mul(P3, P3)
    D12 = tm_sub(P2, one)
    rq = tm_add(one, tm_mul(s33W, P3))
    nrq = tm_neg(rq)
    p3_p = tm_mul(u3, P)
    p3 = tm_mul(p3_p, P2)
    u3x3_P = tm_mul(tm_mul(u3, x3), P)
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    ok_base = okPinv & ok1 & ok2 & ok3 & ok4 & ok5
    q0_kill = ok_base & eval_q0_disk_rig(W2, W4, M, M2, M3, M4, s33W, s32W2, s36W2, x3, x22s34, a23, hX12, hX13, hX23, msum, one_p_s32, P, P2, D12, rq, p3, u3x3_P, x24s38W4M4, p3_p, G1)
    Mc = M.c[0]
    rqc = rq.c[0]
    q_c = (rqc / Mc) ** (1.0 / 3.0)
    YQ = np.where(np.abs(q_c) > 0.0001, 1.0 / (3.0 * Mc * q_c ** 2), 0.0)
    Q0, okQ = tm_root_quad([nrq, zero, zero, M], q_c, YQ)
    Q_list = [Q0, tm_mul_unit(OM1, Q0), tm_mul_unit(OM2, Q0)]
    R21_c = tm_mul(tm_mul(msum, s32W2), D12)
    msM2 = tm_mul(msum, M2)
    R23_0 = tm_sub(one_p_s32, u3x3_P)
    R23_q = tm_mul(a23, M3)
    s32D12 = tm_mul(x3, D12)
    W2hX12 = tm_mul(W2, hX12)
    M2hX13 = tm_mul(M2, hX13)
    C12_p_c = tm_neg(tm_mul(W2hX12, rq))
    C12_c = tm_mul(C12_p_c, P2)
    M2rq = tm_mul(M2, rq)
    P2M2 = tm_mul(P2, M2)
    P2M2p3 = tm_mul(P2M2, p3)
    diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
    hX12_3_D12_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12, 5))
    K12_13_fac = tm_mul(tm_mul(rq, rq), hX12_3_D12_5)
    K13_13_fac = tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2)
    W2P2 = tm_mul(W2, P2)
    all_ok = ok_base & okQ
    for b in range(3):
        Q = Q_list[b]
        Q2 = tm_mul(Q, Q)
        Q6 = tm_pow(Q2, 3)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(R21_c, Q2)
        r2_2p = tm_mul(msM2, D13)
        r2_2 = tm_mul(P2, r2_2p)
        r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
        r2_3 = tm_mul(P2, r2_3p)
        r2_b = tm_add(tm_mul(s32D12, Q2), tm_mul(P2, D13))
        m12 = tm_sub(tm_mul(hX12, r2_2), tm_mul(hX13, r2_1))
        m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
        m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
        m23 = tm_mul(P2, m23p)
        m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
        m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
        m3b_red = tm_sub(r2_b, r2_3)
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        r32_d12 = tm_mul(c13_d12, D23)
        t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
        Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(P2M2, tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
        r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
        Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2M2, D12)), m13)))
        c12_p = tm_mul(C12_p_c, D13)
        c12_0 = tm_mul(c12_p, P2)
        c13_0 = tm_mul(c13_d12, D12)
        cT_0 = tm_mul(tm_mul(x22s34, M2rq), tm_mul(D12, D13))
        cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
        partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
        partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
        P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
        Q12_sq = tm_mul(Q12_p, Q12_p)
        K12_13 = tm_mul(K12_13_fac, Q12_sq)
        K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
        K12_23 = tm_mul(x24s38W4M4, K12_13)
        K13_23 = tm_mul(x24s38W4M4, K13_13)
        K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
        c12 = tm_mul(c12_0, D23)
        c13 = tm_mul(c13_0, D23)
        c23 = tm_mul(tm_mul(x22s34, P2), tm_mul(D12, D13))
        T_num = tm_sub(tm_sub(tm_mul(tm_add(c12, tm_mul(c23, G1)), m2b), tm_mul(c13, m1b)), tm_mul(tm_mul(c23, M2), m12))
        A_m1 = tm_mul(hX12_3_D12_5, Q12_sq)
        B_m1 = tm_mul(W2P2, tm_mul(T_num, T_num))
        k_mod = fac_mod_kill(rq, hX12, D12, Q12_p, s36W2, hX13, P, D13, Q13, x24s38W4M4, hX23, D23, P23_p)
        k_basic = k_mod | tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23)) | tm_nz(tm_sub(K13_23, K23_23)) | m1_reality_kill(A_m1, B_m1)
        if (~k_basic).any():
            k_r13 = eval_R13_S_kill(hX12, hX13, hX23, x22s34, M2, W2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, C12_c, c13_d12, t33)
            k_resT = eval_resT_rig(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, m12)
            k_T0 = eval_T0_split_kill(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, T_rad=0.05)
            k_basic = k_basic | k_r13 | k_resT | k_T0
        all_ok = all_ok & k_basic
    return early_out | q0_kill | all_ok

def verify_local_omega_balls():

    def eval_omega_branch_tm2(r_u, P0, r_p, Qtgt):
        ur = tm_var(1, np.array([UR0 + 0j]), np.array([r_u + 0j]))
        ui = tm_var(2, np.array([UI0 + 0j]), np.array([r_u + 0j]))
        P = tm_var(3, np.array([P0]), np.array([r_p + 0j]))
        one = tm_const(1.0, 1)
        zero = tm_const(0.0, 1)
        u = tm_add(ur, tm_mul(tm_const(1j, 1), ui))
        R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
        R2 = tm_mul(R, R)
        num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
        den_x2 = tm_sub(R2, ur)
        inv_den, ok1 = tm_inv_quad(den_x2)
        x2 = tm_mul(num_x2, inv_den)
        inv_num, ok2 = tm_inv_quad(num_x2)
        mu2 = tm_mul(den_x2, inv_num)
        u2 = tm_mul(u, u)
        inv_u2, ok3 = tm_inv_quad(u2)
        one_p = tm_add(one, tm_mul(mu2, u))
        mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
        mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
        mu3, ok4 = tm_cbrt_quad(mu3_3_r)
        inv_mu3, ok5 = tm_inv_quad(mu3)
        x3 = tm_mul(mu2, inv_mu3)
        s33W = tm_mul(u, mu2)
        M = tm_add(one, s33W)
        M2 = tm_mul(M, M)
        M3 = tm_mul(M2, M)
        M4 = tm_mul(M2, M2)
        u3 = tm_mul(u2, u)
        u4 = tm_mul(u2, u2)
        s32W2 = tm_mul(u2, tm_mul(mu3, mu3))
        s36W2 = tm_mul(u2, tm_mul(mu2, mu2))
        W2 = tm_mul(u2, tm_mul(mu3_3_r, x2))
        W4 = tm_mul(W2, W2)
        inv_mu3_2 = tm_mul(inv_mu3, inv_mu3)
        a23 = tm_mul(inv_mu3_2, inv_mu3)
        x2s32 = inv_mu3
        x22s34 = inv_mu3_2
        hX12 = tm_sub(u2, one)
        hX13 = tm_sub(tm_mul(inv_mu3_2, M2), one)
        hX23 = tm_sub(M2, s32W2)
        one_p_s32 = tm_add(one, x3)
        msum = tm_add(x2s32, one_p_s32)
        x24s38W4M4 = tm_mul(tm_mul(u4, tm_mul(tm_mul(mu3, mu3), tm_mul(x2, x2))), M4)
        P2 = tm_mul(P, P)
        P3 = tm_mul(P2, P)
        P6 = tm_mul(P3, P3)
        D12 = tm_sub(P2, one)
        rq = tm_add(one, tm_mul(s33W, P3))
        nrq = tm_neg(rq)
        p3_p = tm_mul(u3, P)
        p3 = tm_mul(p3_p, P2)
        u3x3_P = tm_mul(tm_mul(u3, x3), P)
        Mc = M.c[0]
        rqc = rq.c[0]
        q_c = np.array([Qtgt], dtype=np.complex128)
        for _ in range(10):
            q_c -= (Mc * q_c ** 3 - rqc) / (3 * Mc * q_c ** 2)
        YQ = 1.0 / (3.0 * Mc * q_c ** 2)
        Q, okQ = tm_root_quad([nrq, zero, zero, M], q_c, YQ)
        Q2 = tm_mul(Q, Q)
        Q6 = tm_pow(Q2, 3)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(tm_mul(tm_mul(msum, s32W2), D12), Q2)
        r2_2p = tm_mul(tm_mul(msum, M2), D13)
        r2_2 = tm_mul(P2, r2_2p)
        r2_3p = tm_mul(Q2, tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q)))
        r2_3 = tm_mul(P2, r2_3p)
        r2_b = tm_add(tm_mul(tm_mul(x3, D12), Q2), tm_mul(P2, D13))
        m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
        m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
        m23 = tm_mul(P2, m23p)
        m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
        m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
        m3b_red = tm_sub(r2_b, r2_3)
        W2hX12 = tm_mul(W2, hX12)
        M2hX13 = tm_mul(M2, hX13)
        G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
        C12_p_c = tm_neg(tm_mul(W2hX12, rq))
        C12_c = tm_mul(C12_p_c, P2)
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
        Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(tm_mul(P2, M2), tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(tm_mul(c13_d12, D23), r2_3p))
        r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
        Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2, M2)), tm_mul(D12, m13))))
        c12_p = tm_mul(C12_p_c, D13)
        c12_0 = tm_mul(c12_p, P2)
        c13_0 = tm_mul(c13_d12, D12)
        cT_0 = tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(D12, D13))
        cT22 = tm_sub(tm_mul(cT_0, r2_2p), tm_mul(c13_0, r2_3p))
        diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
        partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
        partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
        P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
        K12_13 = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12, 5), tm_mul(Q12_p, Q12_p)))
        K13_13 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
        K12_23 = tm_mul(x24s38W4M4, K12_13)
        K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
        f1 = tm_sub(K12_13, K13_13)
        f2 = tm_sub(K12_23, K23_23)
        ok_all = bool((ok1 & ok2 & ok3 & ok4 & ok5 & okQ)[0])
        return dict(ok=ok_all, f1=f1, f2=f2, Q12_p=Q12_p, Q13=Q13, P23_p=P23_p, D12=D12, D13=D13, D23=D23, rq=rq, hX12=hX12, hX13=hX13, hX23=hX23, s36W2=s36W2, P=P, P2=P2, P6=P6, Q2=Q2, Q6=Q6, x24s38W4M4=x24s38W4M4, x22s34=x22s34, M2=M2, W2=W2, W4=W4, M4=M4, G1=G1, p3=p3, C12_c=C12_c, c13_d12=c13_d12, t33=t33)

    def check_tm2_jac_contraction(F1, F2, rhs_bd_fac):

        def row_mat(F):
            c1, c2, c3 = (F.c[1, 0], F.c[2, 0], F.c[3, 0])
            return np.array([[c1.real, c2.real, c3.real, -c3.imag], [c1.imag, c2.imag, c3.imag, c3.real]])
        L = np.vstack([row_mat(F1), row_mat(F2)])
        svals = np.linalg.svd(L, compute_uv=False)
        if svals[-1] < 1e-12:
            return (False, 0.0, 1e+30)
        Linv_norm = float(np.linalg.norm(np.linalg.inv(L), 2))
        q1 = float(np.sum(lean_cAbsHi(F1.c[4:, 0])) + F1.rem[0])
        q2 = float(np.sum(lean_cAbsHi(F2.c[4:, 0])) + F2.rem[0])
        margin = Linv_norm * (2.0 * math.hypot(q1, q2) + rhs_bd_fac)
        return (margin < 0.8, float(svals[-1]), margin)

    def pick_r_z3(check_fn):
        for exp in (7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18):
            r = 1.0 / 2 ** exp
            ok, m = check_fn(r)
            if ok:
                return (True, r, round(float(m), 4))
        ok, m = check_fn(1.0 / 2 ** 18)
        return (bool(ok), 1.0 / 2 ** 18, round(float(m), 4))
    z3_ok = {}

    def chk_w3_b0(r):
        d = eval_omega_branch_tm2(r, OM1, r, 1.0 + 0j)
        if not d['ok']:
            return (False, 999.0)
        rhs = float(tm_hi(d['D13'])[0]) ** 2.5 * math.hypot(math.sqrt(float((tm_hi(d['s36W2']) * tm_hi(d['hX13']) ** 3 * tm_hi(d['P']) ** 2 * tm_hi(d['Q13']) ** 2)[0]) / max(1e-18, float((tm_lo(d['rq']) ** 2 * tm_lo(d['hX12']) ** 3 * tm_lo(d['D12']) ** 5)[0]))), math.sqrt(float((tm_hi(d['x24s38W4M4']) * tm_hi(d['s36W2']) * tm_hi(d['hX13']) ** 3 * tm_hi(d['P']) ** 2 * tm_hi(d['Q13']) ** 2)[0]) / max(1e-18, float((tm_lo(d['hX23']) * tm_lo(d['D23']) ** 5)[0]))))
        ok, _, m = check_tm2_jac_contraction(d['Q12_p'], d['P23_p'], rhs)
        return (ok, m)

    def chk_w3_b1(r):
        d = eval_omega_branch_tm2(r, OM1, r, OM1)
        if not d['ok']:
            return (False, 999.0)
        rhs = float(tm_hi(d['D23'])[0]) ** 2.5 * math.hypot(math.sqrt(float((tm_hi(d['hX23']) * tm_hi(d['P23_p']) ** 2)[0]) / max(1e-18, float((tm_lo(d['x24s38W4M4']) * tm_lo(d['rq']) ** 2 * tm_lo(d['hX12']) ** 3 * tm_lo(d['D12']) ** 5)[0]))), math.sqrt(float((tm_hi(d['hX23']) * tm_hi(d['P23_p']) ** 2)[0]) / max(1e-18, float((tm_lo(d['x24s38W4M4']) * tm_lo(d['s36W2']) * tm_lo(d['hX13']) ** 3 * tm_lo(d['P']) ** 2 * tm_lo(d['D13']) ** 5)[0]))))
        ok, _, m = check_tm2_jac_contraction(d['Q12_p'], d['Q13'], rhs)
        return (ok, m)

    def chk_w3_b2(r):
        d = eval_omega_branch_tm2(r, OM1, r, OM2)
        if not d['ok']:
            return (False, 999.0)
        ok = bool(eval_R13_S_kill(d['hX12'], d['hX13'], d['hX23'], d['x22s34'], d['M2'], d['W2'], d['W4'], d['M4'], d['s36W2'], d['G1'], d['p3'], d['P2'], d['P6'], d['Q2'], d['Q6'], d['D12'], d['D13'], d['D23'], d['C12_c'], d['c13_d12'], d['t33'])[0])
        return (ok, 0.0)

    def chk_w32_b0(r):
        d = eval_omega_branch_tm2(r, OM2, r, 1.0 + 0j)
        if not d['ok']:
            return (False, 999.0)
        rhs = float(tm_hi(d['D13'])[0]) ** 2.5 * math.hypot(math.sqrt(float((tm_hi(d['s36W2']) * tm_hi(d['hX13']) ** 3 * tm_hi(d['P']) ** 2 * tm_hi(d['Q13']) ** 2)[0]) / max(1e-18, float((tm_lo(d['rq']) ** 2 * tm_lo(d['hX12']) ** 3 * tm_lo(d['D12']) ** 5)[0]))), math.sqrt(float((tm_hi(d['x24s38W4M4']) * tm_hi(d['s36W2']) * tm_hi(d['hX13']) ** 3 * tm_hi(d['P']) ** 2 * tm_hi(d['Q13']) ** 2)[0]) / max(1e-18, float((tm_lo(d['hX23']) * tm_lo(d['D23']) ** 5)[0]))))
        ok, _, m = check_tm2_jac_contraction(d['Q12_p'], d['P23_p'], rhs)
        return (ok, m)

    def chk_w32_b2(r):
        d = eval_omega_branch_tm2(r, OM2, r, OM2)
        if not d['ok']:
            return (False, 999.0)
        rhs = float(tm_hi(d['D23'])[0]) ** 2.5 * math.hypot(math.sqrt(float((tm_hi(d['hX23']) * tm_hi(d['P23_p']) ** 2)[0]) / max(1e-18, float((tm_lo(d['x24s38W4M4']) * tm_lo(d['rq']) ** 2 * tm_lo(d['hX12']) ** 3 * tm_lo(d['D12']) ** 5)[0]))), math.sqrt(float((tm_hi(d['hX23']) * tm_hi(d['P23_p']) ** 2)[0]) / max(1e-18, float((tm_lo(d['x24s38W4M4']) * tm_lo(d['s36W2']) * tm_lo(d['hX13']) ** 3 * tm_lo(d['P']) ** 2 * tm_lo(d['D13']) ** 5)[0]))))
        ok, _, m = check_tm2_jac_contraction(d['Q12_p'], d['Q13'], rhs)
        return (ok, m)

    def chk_w32_b1(r):
        d = eval_omega_branch_tm2(r, OM2, r, OM1)
        if not d['ok']:
            return (False, 999.0)
        gu = tm_add(tm_mul_unit(OM1, d['f1']), tm_mul_unit(OM2, d['f2']))
        gp = tm_add(tm_mul_unit(OM2, d['f1']), tm_mul_unit(OM1, d['f2']))
        gu_lin_lo = float(min(abs(gu.c[1, 0]), abs(gu.c[2, 0]))) * 0.98
        gu_quad_u = float(np.sum(lean_cAbsHi(gu.c[4:9, 0])))
        gu_p3 = float(gu.rem[0])
        if gu_lin_lo <= 2.0 * gu_quad_u:
            return (False, float(gu_quad_u / max(gu_lin_lo, 1e-12)))
        u_rat = gu_p3 / (gu_lin_lo - gu_quad_u)
        gp_p2_lo = float(lean_cAbsLo(gp.c[9, 0]))
        gp_u_err = float(np.sum(lean_cAbsHi(gp.c[4:9, 0]))) * u_rat + float(gp.rem[0])
        m = max(gu_quad_u / gu_lin_lo, gp_u_err / max(gp_p2_lo, 1e-12))
        return (m < 0.5, m)

    def chk_p1_b(Qt):

        def fn(r):
            dp1 = eval_omega_branch_tm2(r, 1.0 + 0j, r, Qt)
            if not dp1['ok']:
                return (False, 999.0)
            rhs = float(tm_hi(dp1['D12'])[0]) ** 2.5 * math.hypot(math.sqrt(float((tm_hi(dp1['rq']) ** 2 * tm_hi(dp1['hX12']) ** 3 * tm_hi(dp1['Q12_p']) ** 2)[0]) / max(1e-18, float((tm_lo(dp1['s36W2']) * tm_lo(dp1['hX13']) ** 3 * tm_lo(dp1['P']) ** 2 * tm_lo(dp1['D13']) ** 5)[0]))), math.sqrt(float((tm_hi(dp1['x24s38W4M4']) * tm_hi(dp1['rq']) ** 2 * tm_hi(dp1['hX12']) ** 3 * tm_hi(dp1['Q12_p']) ** 2)[0]) / max(1e-18, float((tm_lo(dp1['hX23']) * tm_lo(dp1['D23']) ** 5)[0]))))
            ok, _, m = check_tm2_jac_contraction(dp1['Q13'], dp1['P23_p'], rhs)
            return (ok, m)
        return fn
    for tag, fn in [('(w3,w3,b0)', chk_w3_b0), ('(w3,w3,b1)', chk_w3_b1), ('(w3,w3,b2)', chk_w3_b2), ('(w3,w3^2,b0)', chk_w32_b0), ('(w3,w3^2,b1)', chk_w32_b1), ('(w3,w3^2,b2)', chk_w32_b2), ('(w3,1,b1)', chk_p1_b(OM1)), ('(w3,1,b2)', chk_p1_b(OM2))]:
        ok, r_v, m_v = pick_r_z3(fn)
        z3_ok[tag] = [bool(ok), r_v, m_v]
    r_w3 = min(z3_ok['(w3,w3,b0)'][1], z3_ok['(w3,w3,b1)'][1], z3_ok['(w3,w3,b2)'][1])
    r_w32 = min(z3_ok['(w3,w3^2,b0)'][1], z3_ok['(w3,w3^2,b1)'][1], z3_ok['(w3,w3^2,b2)'][1])
    skip_in = []
    if all((z3_ok[k][0] for k in ('(w3,w3,b0)', '(w3,w3,b1)', '(w3,w3,b2)'))):
        skip_in.append((UR0, UI0, OM1.real, OM1.imag, r_w3, r_w3))
    if all((z3_ok[k][0] for k in ('(w3,w3^2,b0)', '(w3,w3^2,b1)', '(w3,w3^2,b2)'))):
        skip_in.append((UR0, UI0, OM2.real, OM2.imag, r_w32, r_w32))
    skip_out = []

    def f12_at_w3(P, Qt):
        u = OM1
        M = 1 + u
        M2 = M * M
        M3 = M2 * M
        M4 = M2 * M2
        W2 = u * u
        W4 = W2 * W2
        hX12 = W2 - 1
        hX13 = M2 - 1
        hX23 = M2 - W2
        msum = 3.0
        P2 = P * P
        P3 = P2 * P
        D12 = P2 - 1
        rq = 1 + u * P3
        p3_p = P
        p3 = P3
        Q0 = (rq / M) ** (1 / 3)
        Q = min([Q0, Q0 * OM1, Q0 * OM2], key=lambda q: abs(q - Qt))
        Q2 = Q * Q
        D13 = Q2 - 1
        D23 = Q2 - P2
        r2_1 = msum * W2 * D12 * Q2
        r2_2p = msum * M2 * D13
        r2_2 = P2 * r2_2p
        r2_3p = Q2 * (2 - P + M3 * Q)
        r2_3 = P2 * r2_3p
        r2_b = D12 * Q2 + P2 * D13
        m13 = hX12 * r2_3 - r2_1
        m23p = hX13 * r2_3p - r2_2p
        m1b = hX12 * r2_b - r2_1
        m2b = hX13 * r2_b - r2_2
        m3b = r2_b - r2_3
        G1 = M2 * W2 * hX12
        C12_p = -W2 * hX12 * rq
        C12 = C12_p * P2
        c13_d12 = (rq * Q2 - 1) * M2 * hX13
        t33 = M2 * (rq * D23 - P2 * p3)
        Q12_p = M2 * hX13 * (u * P * D23 + p3 * D13) * r2_b - P2 * M2 * D13 * m23p + t33 * D13 * r2_2p - c13_d12 * D23 * r2_3p
        r31_d13 = C12 * D23 + G1 * P2 * D12
        Q13 = t33 * D12 * m1b - (r31_d13 * m3b - P2 * M2 * D12 * m13)
        c12_p = C12_p * D13
        c12_0 = c12_p * P2
        c13_0 = c13_d12 * D12
        cT22 = M2 * rq * D12 * D13 * r2_2p - c13_0 * r2_3p
        diff13T_p = M2 * hX13 * u * P * D12
        partM = c12_p * P2 * m23p + diff13T_p * r2_1 + hX12 * cT22 - p3_p * (c12_0 * m2b - c13_0 * m1b)
        partG = diff13T_p * r2_b + cT22
        P23_p = M2 * partM + G1 * partG
        K12 = rq ** 2 * hX12 ** 3 * D12 ** 5 * Q12_p ** 2
        K13 = W2 * hX13 ** 3 * P2 * D13 ** 5 * Q13 ** 2
        K23 = hX23 * D23 ** 5 * P23_p ** 2
        return (K12 - K13, M4 * W4 * K12 - K23)
    found_P = []
    seeds = [-0.7185 - 0.28319j, -0.67058 + 0.57225j, -0.02388 - 0.99971j, +0.64387 + 0.22126j, +0.53461 + 0.54753j, -0.86287 + 0.73635j, +0.91294 + 0.935j, +1.38908 + 0.47736j]
    for P_seed in seeds:
        for Qt in [1.0 + 0j, OM1, OM2]:
            P_cur = P_seed
            for _ in range(18):
                f1v, f2v = f12_at_w3(P_cur, Qt)
                if abs(f1v) < 1e-11:
                    break
                df1 = (f12_at_w3(P_cur + 1e-07, Qt)[0] - f1v) / 1e-07
                if abs(df1) < 1e-12:
                    break
                P_cur -= f1v / df1
            if not np.isfinite(P_cur) or abs(P_cur) > 5.0:
                continue
            f1v, f2v = f12_at_w3(P_cur, Qt)
            if abs(f1v) < 1e-10 and abs(f2v) < 1e-10 and (abs(1.0 + OM1 * P_cur ** 3) > 0.05) and (abs(P_cur - 1.0) > 0.0625) and (min(abs(P_cur - OM1), abs(P_cur - OM2)) > 0.05):
                if all((abs(P_cur - p0) > 0.001 for p0, _ in found_P)):
                    found_P.append((P_cur, Qt))
    r9_verified = []
    for P_rt, Qt in found_P:

        def chk_r9(r):
            dr = eval_omega_branch_tm2(r, P_rt, r, Qt)
            if not dr['ok']:
                return (False, 999.0)
            ok_k, s_k, m_k = check_tm2_jac_contraction(dr['f1'], dr['f2'], 0.0)
            if not ok_k:
                return (False, m_k)
            for Qt2 in [1.0 + 0j, OM1, OM2]:
                if abs(Qt2 - Qt) < 0.1:
                    continue
                dr2 = eval_omega_branch_tm2(r, P_rt, r, Qt2)
                if not (dr2['ok'] and bool((tm_nz(dr2['f1']) | tm_nz(dr2['f2']))[0])):
                    return (False, 999.0)
            return (True, m_k)
        ok_tot, r_k, m_k = pick_r_z3(chk_r9)
        r9_verified.append(dict(P=f'{P_rt.real:+.5f}{P_rt.imag:+.5f}j', absP=round(abs(P_rt), 4), ok=bool(ok_tot), r=r_k, margin=m_k))
        if ok_tot:
            if abs(P_rt) <= 1.01:
                skip_in.append((UR0, UI0, P_rt.real, P_rt.imag, r_k, r_k))
            else:
                Pi_rt = 1.0 / P_rt
                skip_out.append((UR0, UI0, Pi_rt.real, Pi_rt.imag, r_k, r_k / abs(P_rt) ** 2))
    return (skip_in, skip_out, dict(z3_ok=z3_ok, r9_verified=r9_verified))

def eval_B6_WMID_smallPi(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    Zc = (lo[:, 1] + hi[:, 1]) / 2 + 1j * (lo[:, 2] + hi[:, 2]) / 2
    rZ = 0.5 * np.hypot(hi[:, 1] - lo[:, 1], hi[:, 2] - lo[:, 2]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    Z = tm_var(3, Zc, rZ.astype(complex))
    Pi = TM2(np.zeros((10, N), dtype=np.complex128), np.full(N, 1.0 / 8.0))
    s3 = tm_mul(Z, Pi)
    one = tm_const(1.0, N)
    two = tm_const(2.0, N)
    x2_2 = tm_mul(x2, x2)
    x2_3 = tm_mul(x2_2, x2)
    s3_2 = tm_mul(s3, s3)
    s3_3 = tm_mul(s3_2, s3)
    s3_4 = tm_mul(s3_2, s3_2)
    s3_6 = tm_mul(s3_3, s3_3)
    a23 = tm_mul(x2_3, s3_6)
    c4 = tm_mul(a23, s3_6)
    t0 = tm_mul(a23, s3_3)
    c3 = tm_add(t0, t0)
    c2 = tm_add(tm_add(a23, s3_6), one)
    c1 = tm_add(s3_3, s3_3)
    W, okW = tm_root_quad([one, c1, c2, c3, c4], np.full(N, 1j), np.full(N, -0.5j))
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    msum = tm_add(x2s32, tm_add(one, s3_2))
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    Pi2 = tm_mul(Pi, Pi)
    Pi3 = tm_mul(Pi2, Pi)
    Pi4 = tm_mul(Pi2, Pi2)
    Pi6 = tm_mul(Pi3, Pi3)
    Z2 = tm_mul(Z, Z)
    Z3 = tm_mul(Z2, Z)
    D12m = tm_sub(one, Pi2)
    rq = tm_add(one, tm_mul(Z3, W))
    dQm0 = np.full(N, 1j / 3.0)
    for _ in range(10):
        dQm0 -= (3 * dQm0 + 3 * Zc ** 3 * dQm0 ** 2 + Zc ** 6 * dQm0 ** 3 - 1j) / (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2)
    YdQ = 1.0 / (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2)
    dQm, okQ = tm_root_quad([tm_neg(tm_mul(W, tm_sub(one, Pi3))), tm_sc(M, 3.0), tm_sc(tm_mul(M, Z3), 3.0), tm_mul(M, tm_mul(Z3, Z3))], dQm0, YdQ)
    Q0 = tm_add(one, tm_mul(Z3, dQm))
    p3m = tm_mul(a23, tm_mul(Z3, W3))
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    all_ok = okW & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_n = tm_mul(dQm, tm_add(Q, one))
            D13 = tm_mul(Z3, D13_n)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_mn = tm_mul(tm_add(tm_mul(W, Q2), D13_n), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            Q12_mn = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(W, D23m), tm_mul(tm_mul(a23, W3), D13)), r2b_m)), tm_mul(M2, tm_mul(D13_n, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13_n), r22p_m))), tm_mul(tm_mul(c13_mn, D23m), r23p_m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            K12_mn = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12m, 5), tm_mul(Q12_mn, Q12_mn)))
            K13_mn = tm_mul(tm_mul(tm_mul(Pi6, W2), tm_pow(hX13, 3)), tm_mul(tm_pow(D13, 5), tm_mul(Q13_m, Q13_m)))
            all_ok = all_ok & tm_nz(tm_sub(K12_mn, K13_mn))
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m2b_m = tm_sub(tm_mul(hX13, r2b_m), tm_mul(x22s34, r22p_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_m = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            cTM_m = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13), r22p_m)), tm_mul(tm_mul(c13_m, D12m), r23p_m))
            Q12_m = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(Z3, W), D23m), tm_mul(p3m, D13)), r2b_m)), tm_mul(M2, tm_mul(D13, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13), r22p_m))), tm_mul(tm_mul(c13_m, D23m), r23p_m))
            M2_m1_z3 = tm_mul(tm_mul(Pi3, W), tm_add(two, s33W))
            one_p_h12M2_z3 = tm_sub(tm_mul(tm_mul(x2_2, tm_mul(Z3, Pi6)), tm_mul(W2, M2)), M2_m1_z3)
            brack_z3 = tm_sub(tm_mul(tm_mul(Q2, hX12), tm_sub(W3, tm_mul(tm_mul(x2_3, tm_mul(Z3, Pi6)), tm_mul(W2, M2)))), tm_mul(tm_mul(Q2, Pi2), one_p_h12M2_z3))
            x22ZPi4 = tm_mul(x2_2, tm_mul(Z, Pi4))
            Diff_b12_Z3 = tm_sub(tm_sub(tm_add(tm_add(tm_add(tm_sub(tm_mul(tm_mul(M2hX13, D13), tm_mul(r23p_m, brack_z3)), tm_mul(tm_mul(M2, D13), tm_mul(tm_mul(x22ZPi4, r22p_m), tm_sub(tm_mul(tm_mul(Q2, W2hX12), rq), one)))), tm_mul(tm_mul(tm_mul(W, Q2), M2hX13), tm_mul(r23p_m, tm_sub(tm_mul(tm_mul(Q2, M2), tm_mul(hX12, D12m)), D23m)))), tm_mul(M2hX13, tm_mul(tm_add(tm_mul(W, D23m), tm_mul(tm_mul(a23, W3), D13)), r2b_m))), tm_mul(x22ZPi4, tm_mul(tm_mul(t33_m, D13), r22p_m))), tm_mul(tm_mul(Q2, M2), tm_sub(tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12m, Pi2), r21_m)), tm_mul(hX12, tm_mul(tm_mul(x22ZPi4, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13), r22p_m)))), tm_mul(tm_mul(a23, W3), tm_neg(tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13, m2b_m)), tm_mul(tm_mul(c13_m, D12m), m1b_m))))))), tm_mul(tm_mul(Q2, tm_mul(tm_mul(x2_3, tm_mul(Z3, Pi6)), tm_mul(W2hX12, M2))), tm_add(tm_mul(tm_mul(M2hX13, tm_mul(Z3, W)), tm_mul(D12m, r2b_m)), cTM_m)))
            L_half = 0.5 * tm_lo(Diff_b12_Z3)
            nQ2_hi = tm_hi(Q2)
            ok_c1 = (L_half > 0) & (tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12m) ** 5 * L_half ** 2 > (1 / 8.0) ** 6 * tm_hi(W) ** 2 * tm_hi(hX13) ** 3 * tm_hi(D13) ** 5 * tm_hi(Q13_m) ** 2)
            ok_c2 = (L_half > 0) & (tm_lo(hX23) * tm_lo(D23m) ** 5 * (L_half / nQ2_hi) ** 2 > hi[:, 0] ** 4 * tm_hi(Z) ** 2 * (1 / 8.0) ** 8 * tm_hi(W) ** 4 * tm_hi(M) ** 4 * tm_hi(rq) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12m) ** 5 * tm_hi(Q12_m) ** 2)
            all_ok = all_ok & ok_c1 & ok_c2
    return all_ok

def eval_B6_WMID_outer(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Pic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rPi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    Pi = tm_var(3, Pic, rPi.astype(complex))
    one = tm_const(1.0, N)
    inv_Pi, okPi = tm_inv_quad(Pi)
    Z = tm_mul(s3, inv_Pi)
    out = (tm_lo(Pi) > 1.0001) | (tm_hi(Pi) < 1.0 / 8.0) | (tm_lo(Z) > 0.5001) | (tm_hi(tm_sub(Pi, one)) < 1.0 / 18.0)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    msum = tm_add(x2s32, tm_add(one, s3_2))
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    Pi2 = tm_mul(Pi, Pi)
    Pi3 = tm_mul(Pi2, Pi)
    Pi6 = tm_mul(Pi3, Pi3)
    Z2 = tm_mul(Z, Z)
    Z3 = tm_mul(Z2, Z)
    D12m = tm_sub(one, Pi2)
    rq = tm_add(one, tm_mul(Z3, W))
    b3c = s3c ** 3
    Mc = 1.0 + b3c * W0
    Zc = s3c / np.where(np.abs(Pic) > 1e-06, Pic, 1.0)
    dQm0 = W0 * (1.0 - Pic ** 3) / (3.0 * Mc)
    for _ in range(10):
        f = Mc * (3 * dQm0 + 3 * Zc ** 3 * dQm0 ** 2 + Zc ** 6 * dQm0 ** 3) - W0 * (1.0 - Pic ** 3)
        fp = Mc * (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2)
        dQm0 -= f / np.where(np.abs(fp) > 1e-12, fp, 1.0)
    YdQ = 1.0 / (Mc * (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2))
    dQm, okQ = tm_root_quad([tm_neg(tm_mul(W, tm_sub(one, Pi3))), tm_sc(M, 3.0), tm_sc(tm_mul(M, Z3), 3.0), tm_mul(M, tm_mul(Z3, Z3))], dQm0, YdQ)
    Q0 = tm_add(one, tm_mul(Z3, dQm))
    p3m = tm_mul(a23, tm_mul(Z3, W3))
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W4, M4))
    all_ok = okPi & okW & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_n = tm_mul(dQm, tm_add(Q, one))
            D13 = tm_mul(Z3, D13_n)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m2b_m = tm_sub(tm_mul(hX13, r2b_m), tm_mul(x22s34, r22p_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_mn = tm_mul(tm_add(tm_mul(W, Q2), D13_n), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            Q12_mn = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(W, D23m), tm_mul(tm_mul(a23, W3), D13)), r2b_m)), tm_mul(M2, tm_mul(D13_n, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13_n), r22p_m))), tm_mul(tm_mul(c13_mn, D23m), r23p_m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            cTM_mn = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13_n), r22p_m)), tm_mul(tm_mul(c13_mn, D12m), r23p_m))
            partM_mn = tm_sub(tm_add(tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13_n, m23p_m))), tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12m, Pi2), r21_m))), tm_mul(hX12, cTM_mn)), tm_mul(p3m, tm_neg(tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13_n, m2b_m)), tm_mul(tm_mul(c13_mn, D12m), m1b_m)))))
            partG_mn = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(D12m, r2b_m)), tm_mul(x22s34, cTM_mn))
            P23_mn = tm_add(tm_mul(M2, partM_mn), tm_mul(G1, partG_mn))
            K12_mn = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12m, 5), tm_mul(Q12_mn, Q12_mn)))
            K13_mn = tm_mul(tm_mul(tm_mul(Pi6, W2), tm_pow(hX13, 3)), tm_mul(tm_pow(D13, 5), tm_mul(Q13_m, Q13_m)))
            K12_23 = tm_mul(tm_mul(x24s38W4M4, tm_mul(Pi6, Pi2)), K12_mn)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23m, 5)), tm_mul(P23_mn, P23_mn))
            c12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(Q12_mn) ** 2
            c13_hi = tm_hi(Pi) ** 6 * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(Q13_m) ** 2
            c23_lo = tm_lo(hX23) * tm_lo(P23_mn) ** 2
            c13_23_hi = tm_hi(x24s38W4M4) * tm_hi(Pi) ** 8 * c13_hi
            k_tri = tm_nz(D13_n) & (c12_lo > 32.0 * c13_hi) & (c23_lo > 32.0 * c13_23_hi)
            killed = tm_nz(tm_sub(K12_mn, K13_mn)) | tm_nz(tm_sub(K12_23, K23_23)) | k_tri
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m2b_m = tm_sub(tm_mul(hX13, r2b_m), tm_mul(x22s34, r22p_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_m = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            Q12_m = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(Z3, W), D23m), tm_mul(p3m, D13)), r2b_m)), tm_mul(M2, tm_mul(D13, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13), r22p_m))), tm_mul(tm_mul(c13_m, D23m), r23p_m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            cTM_m = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13), r22p_m)), tm_mul(tm_mul(c13_m, D12m), r23p_m))
            partM_m = tm_sub(tm_add(tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13, m23p_m))), tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(Z3, tm_mul(D12m, Pi2)), r21_m))), tm_mul(hX12, cTM_m)), tm_mul(p3m, tm_neg(tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13, m2b_m)), tm_mul(tm_mul(c13_m, D12m), m1b_m)))))
            partG_m = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(Z3, D12m), r2b_m)), tm_mul(x22s34, cTM_m))
            P23_m = tm_add(tm_mul(M2, partM_m), tm_mul(G1, partG_m))
            K12_m = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12m, 5), tm_mul(Q12_m, Q12_m)))
            K13_m = tm_mul(tm_mul(tm_mul(tm_mul(Z3, Z3), tm_mul(Pi6, W2)), tm_pow(hX13, 3)), tm_mul(tm_pow(D13, 5), tm_mul(Q13_m, Q13_m)))
            K12_23 = tm_mul(tm_mul(x24s38W4M4, tm_mul(Pi6, Pi2)), K12_m)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23m, 5)), tm_mul(P23_m, P23_m))
            killed = tm_nz(tm_sub(K12_m, K13_m)) | tm_nz(tm_sub(K12_23, K23_23))
        all_ok = all_ok & killed
    return out | all_ok

def eval_B7_WINF_BULK(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Xic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rXi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    Xi = tm_var(3, Xic, rXi.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    s3Xi = tm_mul(s3, Xi)
    out = (tm_lo(Xi) > 2.001) | (tm_hi(Xi) < 1.0 / 16.0 - 1e-05) | (tm_lo(s3Xi) > 1.0001) | (tm_hi(tm_sub(s3Xi, one)) < 1.0 / 18.0)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    Xi2 = tm_mul(Xi, Xi)
    Xi3 = tm_mul(Xi2, Xi)
    Xi5 = tm_mul(Xi3, Xi2)
    D12i = tm_sub(one, tm_mul(s3_2, Xi2))
    rqs = tm_add(Xi3, W)
    nrqs = tm_neg(rqs)
    rqs_hi = tm_hi(rqs)
    M_lo = tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * (1.0 + R_MUL), 1e+30)
    cand_q0 = okW & (qsr < 0.35)
    q0_kill = np.zeros(N, dtype=bool)
    if cand_q0.any():
        Qs_d = TM2(np.zeros((10, N), dtype=np.complex128), np.where(cand_q0, qsr, 0.0))
        Qs2_d = tm_mul(Qs_d, Qs_d)
        D13i_d = tm_sub(Qs2_d, Xi2)
        D23i_d = tm_sub(tm_mul(s3_2, Qs2_d), one)
        r21_d = tm_mul(tm_mul(tm_mul(msum, W2), D12i), Qs2_d)
        r22p_d = tm_mul(tm_mul(msum, M2), D13i_d)
        r23p_d = tm_mul(Qs2_d, tm_add(tm_mul(one_p_s32, Xi), tm_mul(a23, tm_sub(tm_mul(M3, Qs_d), tm_mul(s3_4, W3)))))
        r2b_d = tm_add(tm_mul(tm_mul(s3_2, D12i), Qs2_d), D13i_d)
        m1b_d = tm_sub(tm_mul(hX12, r2b_d), tm_mul(x22s36, r21_d))
        m2b_d = tm_sub(tm_mul(hX13, r2b_d), tm_mul(x22s34, r22p_d))
        m23p_d = tm_sub(tm_mul(hX13, r23p_d), tm_mul(tm_mul(x22s34, Xi), r22p_d))
        M2hX13 = tm_mul(M2, hX13)
        W2hX12 = tm_mul(W2, hX12)
        G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
        c13_d = tm_mul(tm_sub(tm_mul(rqs, Qs2_d), Xi5), M2hX13)
        t33_d = tm_mul(M2, tm_sub(tm_mul(rqs, D23i_d), tm_mul(a23, W3)))
        Q12_d = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, Xi3), D23i_d), tm_mul(tm_mul(a23, tm_mul(W3, Xi)), D13i_d)), r2b_d)), tm_mul(tm_mul(M2, Xi3), tm_mul(D13i_d, m23p_d))), tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(t33_d, D13i_d), r22p_d))), tm_mul(tm_mul(c13_d, D23i_d), r23p_d))
        cTM_d = tm_sub(tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(M2, rqs), tm_mul(tm_mul(D12i, D13i_d), r22p_d))), tm_mul(tm_mul(c13_d, D12i), r23p_d))
        W2hX12rqsD13 = tm_mul(tm_mul(W2hX12, rqs), D13i_d)
        pM_d = tm_add(tm_add(tm_neg(tm_mul(W2hX12rqsD13, tm_mul(Xi2, m23p_d))), tm_mul(tm_mul(x22s36, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, Xi5), r21_d))), tm_add(tm_mul(hX12, tm_mul(Xi2, cTM_d)), tm_mul(tm_mul(a23, W3), tm_add(tm_mul(W2hX12rqsD13, m2b_d), tm_mul(tm_mul(c13_d, D12i), m1b_d)))))
        pG_d = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, Xi5), r2b_d)), tm_mul(x22s34, tm_mul(Xi2, cTM_d)))
        P23_d = tm_add(tm_mul(M2, pM_d), tm_mul(G1, pG_d))
        k23_lo = tm_lo(Xi) ** 2 * tm_lo(hX23) * tm_lo(D23i_d) ** 5 * tm_lo(P23_d) ** 2
        k12_hi = tm_hi(x22s34) ** 2 * tm_hi(W4) * tm_hi(M4) * rqs_hi ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12i) ** 5 * tm_hi(Q12_d) ** 2
        q0_kill = cand_q0 & (k23_lo > k12_hi)
    Mc = M.c[0]
    rqsc = rqs.c[0]
    qsc = (rqsc / Mc) ** (1.0 / 3.0)
    YQs = np.where(np.abs(qsc) > 0.0001, 1.0 / (3.0 * Mc * qsc ** 2), 0.0)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    W2hX12rqs = tm_mul(W2hX12, rqs)
    W4M4 = tm_mul(W4, M4)
    K12_13_fac = tm_mul(tm_mul(tm_mul(rqs, rqs), tm_pow(hX12, 3)), tm_pow(D12i, 5))
    K13_13_fac = tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3))
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), W4M4)
    all_ok = okW & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r21_i = tm_mul(tm_mul(tm_mul(msum, W2), D12i), Qs2)
        r22p_i = tm_mul(tm_mul(msum, M2), D13i)
        r23p_i = tm_mul(Qs2, tm_add(tm_mul(one_p_s32, Xi), tm_mul(a23, tm_sub(tm_mul(M3, Qs), tm_mul(s3_4, W3)))))
        r2b_i = tm_add(tm_mul(tm_mul(s3_2, D12i), Qs2), D13i)
        m13_i = tm_sub(tm_mul(hX12, r23p_i), tm_mul(tm_mul(x22s36, Xi), r21_i))
        m23p_i = tm_sub(tm_mul(hX13, r23p_i), tm_mul(tm_mul(x22s34, Xi), r22p_i))
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m2b_i = tm_sub(tm_mul(hX13, r2b_i), tm_mul(x22s34, r22p_i))
        m3b_i = tm_sub(tm_mul(Xi, r2b_i), r23p_i)
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), tm_mul(a23, W3)))
        Q12_i = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, Xi3), D23i), tm_mul(tm_mul(a23, tm_mul(W3, Xi)), D13i)), r2b_i)), tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, m23p_i))), tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(t33_i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D23i), r23p_i))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        Q13_i = tm_sub(tm_add(tm_mul(tm_mul(Xi, tm_mul(t33_i, D12i)), m1b_i), tm_mul(tm_mul(M2, tm_mul(Xi3, D12i)), m13_i)), tm_mul(r31_i, m3b_i))
        cTM_i = tm_sub(tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(M2, rqs), tm_mul(tm_mul(D12i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D12i), r23p_i))
        W2hX12rqsD13 = tm_mul(W2hX12rqs, D13i)
        pM_i = tm_add(tm_add(tm_neg(tm_mul(W2hX12rqsD13, tm_mul(Xi2, m23p_i))), tm_mul(tm_mul(x22s36, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, Xi5), r21_i))), tm_add(tm_mul(hX12, tm_mul(Xi2, cTM_i)), tm_mul(tm_mul(a23, W3), tm_add(tm_mul(W2hX12rqsD13, m2b_i), tm_mul(tm_mul(c13_i, D12i), m1b_i)))))
        pG_i = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, Xi5), r2b_i)), tm_mul(x22s34, tm_mul(Xi2, cTM_i)))
        P23_i = tm_add(tm_mul(M2, pM_i), tm_mul(G1, pG_i))
        K12_13 = tm_mul(K12_13_fac, tm_mul(Q12_i, Q12_i))
        K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13i, 5), tm_mul(Q13_i, Q13_i)))
        K12_23 = tm_mul(x24s38W4M4, K12_13)
        K23_23 = tm_mul(tm_mul(Xi2, tm_mul(hX23, tm_pow(D23i, 5))), tm_mul(P23_i, P23_i))
        k12_lo = tm_lo(rqs) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12i) ** 5 * tm_lo(Q12_i) ** 2
        k12_hi = tm_hi(rqs) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12i) ** 5 * tm_hi(Q12_i) ** 2
        k13_lo = tm_lo(s3_6) * tm_lo(W2) * tm_lo(hX13) ** 3 * tm_lo(D13i) ** 5 * tm_lo(Q13_i) ** 2
        k13_hi = tm_hi(s3_6) * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(D13i) ** 5 * tm_hi(Q13_i) ** 2
        k23_lo = tm_lo(Xi) ** 2 * tm_lo(hX23) * tm_lo(D23i) ** 5 * tm_lo(P23_i) ** 2
        k23_hi = tm_hi(Xi) ** 2 * tm_hi(hX23) * tm_hi(D23i) ** 5 * tm_hi(P23_i) ** 2
        x24_lo, x24_hi = (tm_lo(x24s38W4M4), tm_hi(x24s38W4M4))
        k_mod7 = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (x24_lo * k12_lo > k23_hi) | (k23_lo > x24_hi * k12_hi)
        all_ok = all_ok & (k_mod7 | tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23)))
    return out | q0_kill | all_ok

def eval_B8_WINF_ANN(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    a23_lo = lo[:, 0] ** 3 * lo[:, 1] ** 6
    empty = 8.0 * a23_lo > 1.0 / 16.0
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    Xi = TM2(np.zeros((10, N), dtype=np.complex128), np.full(N, 1.0 / 16.0))
    t = TM2(np.zeros((10, N), dtype=np.complex128), np.full(N, 1.0 / 8.0))
    Xi2 = tm_mul(Xi, Xi)
    Xi3 = tm_mul(Xi2, Xi)
    Xi5 = tm_mul(Xi3, Xi2)
    D12i = tm_sub(one, tm_mul(s3_2, Xi2))
    rqs = tm_add(Xi3, W)
    nrqs = tm_neg(rqs)
    Mc = M.c[0]
    qsc = (W0 / Mc) ** (1.0 / 3.0)
    YQs = 1.0 / (3.0 * Mc * qsc ** 2)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    W2hX12rqs = tm_mul(W2hX12, rqs)
    K12_13_fac = tm_mul(tm_mul(tm_mul(rqs, rqs), tm_pow(hX12, 3)), tm_pow(D12i, 5))
    K13_13_fac = tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3))
    all_ok = okW & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r21_i = tm_mul(tm_mul(tm_mul(msum, W2), D12i), Qs2)
        r22p_i = tm_mul(tm_mul(msum, M2), D13i)
        r23p_t = tm_mul(Qs2, tm_add(one_p_s32, tm_mul(t, tm_sub(tm_mul(M3, Qs), tm_mul(s3_4, W3)))))
        r2b_i = tm_add(tm_mul(tm_mul(s3_2, D12i), Qs2), D13i)
        m13_t = tm_sub(tm_mul(hX12, r23p_t), tm_mul(x22s36, r21_i))
        m23p_t = tm_sub(tm_mul(hX13, r23p_t), tm_mul(x22s34, r22p_i))
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m3b_t = tm_sub(r2b_i, r23p_t)
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), tm_mul(a23, W3)))
        Q12_t = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, Xi2), D23i), tm_mul(tm_mul(a23, W3), D13i)), r2b_i)), tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, m23p_t))), tm_mul(x22s34, tm_mul(tm_mul(t33_i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D23i), r23p_t))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        Q13_t = tm_sub(tm_add(tm_mul(tm_mul(t33_i, D12i), m1b_i), tm_mul(tm_mul(M2, tm_mul(Xi3, D12i)), m13_t)), tm_mul(r31_i, m3b_t))
        K12_13 = tm_mul(K12_13_fac, tm_mul(Q12_t, Q12_t))
        K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13i, 5), tm_mul(Q13_t, Q13_t)))
        all_ok = all_ok & tm_nz(tm_sub(K12_13, K13_13))
    return empty | all_ok

def verify_s3_1_conjsym_ball():
    x2_0 = 0.24464216602024103
    s3_0 = 1.0
    ze_0 = 0.001197414468139564 - 0.0011988817810841264j
    a23 = x2_0 ** 3
    W0 = (-1.0 + 1j) / 2.0
    for _ in range(20):
        W0 -= (1 + 2 * W0 + (a23 + 2) * W0 ** 2 + 2 * a23 * W0 ** 3 + a23 * W0 ** 4) / (2 + 2 * (a23 + 2) * W0 + 6 * a23 * W0 ** 2 + 4 * a23 * W0 ** 3)
    M0 = 1.0 + W0
    rqs0 = (a23 * ze_0) ** 3 + W0
    Qs0 = min([(rqs0 / M0) ** (1 / 3) * OM1 ** k for k in range(3)], key=lambda q: abs(q + 1j))
    eta_0 = (ze_0 - (W0 ** 3 - M0 ** 3 * Qs0) / 2.0) / x2_0 ** 2

    def chk(exp):
        rx = 1.0 / 2 ** exp
        rs = 1.0 / 2 ** (exp + 2)
        re = 1.0 / 2 ** (exp + 4)
        x2 = tm_var(1, np.array([x2_0 + 0j]), np.array([rx + 0j]))
        s3 = tm_var(2, np.array([s3_0 + 0j]), np.array([rs + 0j]))
        eta = tm_var(3, np.array([eta_0]), np.array([re + 0j]))
        one = tm_const(1.0, 1)
        zero = tm_const(0.0, 1)
        W, okW, Wc, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23_t = solve_W_tm2(x2, s3, np.array([x2_0]), np.array([s3_0]))
        s33W = tm_mul(s3_3, W)
        M = tm_add(one, s33W)
        W2 = tm_mul(W, W)
        M2 = tm_mul(M, M)
        W3 = tm_mul(W2, W)
        M3 = tm_mul(M2, M)
        W4 = tm_mul(W2, W2)
        M4 = tm_mul(M2, M2)
        x2s32 = tm_mul(x2, s3_2)
        x22s34 = tm_mul(x2_2, s3_4)
        x22s36 = tm_mul(x2_2, s3_6)
        one_p_s32 = tm_add(one, s3_2)
        inv_1s, ok1s = tm_inv_quad(one_p_s32)
        Mc = M.c[0]
        qsc0 = np.array([-1j], dtype=np.complex128)
        for _ in range(10):
            qsc0 -= (Mc * qsc0 ** 3 - Wc) / (3 * Mc * qsc0 ** 2)
        Qs_base, okQb = tm_root_quad([tm_neg(W), zero, zero, M], qsc0, 1.0 / (3 * Mc * qsc0 ** 2))
        ze = tm_add(tm_mul(tm_sub(tm_mul(s3_4, W3), tm_mul(M3, Qs_base)), inv_1s), tm_mul(x22s34, eta))
        Xi = tm_mul(a23_t, ze)
        Xi2 = tm_mul(Xi, Xi)
        Xi3 = tm_mul(Xi2, Xi)
        Xi5 = tm_mul(Xi3, Xi2)
        D12i = tm_sub(one, tm_mul(s3_2, Xi2))
        rqs = tm_add(Xi3, W)
        nrqs = tm_neg(rqs)
        Qs, okQ = tm_root_quad([nrqs, zero, zero, M], qsc0, 1.0 / (3 * Mc * qsc0 ** 2))
        den_q = tm_mul(M, tm_add(tm_add(tm_mul(Qs, Qs), tm_mul(Qs, Qs_base)), tm_mul(Qs_base, Qs_base)))
        inv_dq, okdq = tm_inv_quad(den_q)
        dq_e = tm_mul(tm_mul(a23_t, tm_mul(x2s32, tm_pow(ze, 3))), inv_dq)
        Qs2 = tm_mul(Qs, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r23p_e = tm_mul(Qs2, tm_add(tm_mul(one_p_s32, eta), tm_mul(M3, dq_e)))
        hX12 = tm_sub(tm_mul(x22s36, W2), one)
        hX13 = tm_sub(tm_mul(x22s34, M2), one)
        hX23 = tm_sub(M2, tm_mul(s3_2, W2))
        msum = tm_add(x2s32, one_p_s32)
        M2hX13 = tm_mul(M2, hX13)
        W2hX12 = tm_mul(W2, hX12)
        G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
        W2hX12rqs = tm_mul(W2hX12, rqs)
        W4M4 = tm_mul(W4, M4)
        Xi_d = tm_mul(x2s32, ze)
        a23_d = x2s32
        r21_i = tm_mul(tm_mul(tm_mul(msum, W2), D12i), Qs2)
        r22p_i = tm_mul(tm_mul(msum, M2), D13i)
        r2b_i = tm_add(tm_mul(tm_mul(s3_2, D12i), Qs2), D13i)
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m2b_i = tm_sub(tm_mul(hX13, r2b_i), tm_mul(x22s34, r22p_i))
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        r32_i = tm_mul(c13_i, D23i)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), tm_mul(a23_t, W3)))
        q33_i = tm_mul(t33_i, D13i)
        r32_eff = tm_add(r32_i, tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, hX13)))
        Q12_0z = tm_add(tm_add(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, tm_mul(Xi, Xi_d)), D23i), tm_mul(tm_mul(W3, a23_d), D13i)), r2b_i)), tm_mul(tm_mul(M2, tm_mul(Xi2, a23_d)), tm_mul(D13i, tm_mul(tm_mul(x22s34, ze), r22p_i)))), tm_mul(q33_i, r22p_i))
        Q12_e = tm_sub(tm_mul(ze, Q12_0z), tm_mul(r32_eff, r23p_e))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        m1b_1 = tm_mul(s3_2, tm_sub(tm_mul(W2, r2b_i), r21_i))
        m2b_1 = tm_sub(tm_mul(M2, r2b_i), r22p_i)
        c13_1 = tm_sub(tm_mul(tm_mul(rqs, Qs2), M4), tm_mul(tm_mul(Xi2, tm_mul(Xi2, Xi_d)), M2hX13))
        d12_1 = tm_neg(tm_mul(s3_2, tm_mul(Xi, Xi_d)))
        d13_1 = tm_neg(tm_mul(Xi, Xi_d))
        h12D13_1 = tm_sub(tm_mul(tm_mul(s3_2, W2), D13i), d13_1)
        t1_red = tm_mul(tm_mul(W2, rqs), tm_add(tm_neg(tm_mul(Qs2, m2b_1)), tm_mul(h12D13_1, m2b_i)))
        rqsQ2M2 = tm_mul(tm_mul(rqs, Qs2), M2)
        c13D12_1 = tm_sub(tm_mul(c13_1, D12i), tm_mul(rqsQ2M2, d12_1))
        t2_red = tm_add(tm_neg(tm_mul(rqsQ2M2, m1b_1)), tm_mul(c13D12_1, m1b_i))
        core_red = tm_sub(tm_add(t1_red, t2_red), tm_mul(tm_mul(rqsQ2M2, r2b_i), tm_mul(a23_d, W2)))
        r23p_z = tm_mul(x22s34, r23p_e)
        m23p_z = tm_sub(tm_mul(hX13, r23p_z), tm_mul(tm_mul(x22s34, ze), r22p_i))
        cTM_z = tm_sub(tm_mul(tm_mul(x22s34, ze), tm_mul(tm_mul(M2, rqs), tm_mul(tm_mul(D12i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D12i), r23p_z))
        W2hX12rqsD13i = tm_mul(W2hX12rqs, D13i)
        Xi_d2 = tm_mul(Xi, Xi_d)
        pM1_red = tm_add(tm_neg(tm_mul(W2hX12rqsD13i, tm_mul(Xi_d2, m23p_z))), tm_mul(tm_mul(s3_2, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, tm_mul(Xi2, tm_mul(Xi2, ze))), r21_i)))
        pM2_red = tm_add(tm_mul(hX12, tm_mul(Xi_d2, cTM_z)), tm_mul(W3, core_red))
        pG_red = tm_add(tm_mul(tm_mul(M2hX13, W), tm_mul(tm_mul(D12i, tm_mul(Xi2, tm_mul(Xi2, ze))), r2b_i)), tm_mul(Xi2, cTM_z))
        P23_red = tm_add(tm_mul(M2, tm_add(pM1_red, pM2_red)), tm_mul(G1, pG_red))
        t33_1 = tm_neg(tm_mul(M2, tm_mul(a23_d, W3)))
        M2rqsD23 = tm_mul(M2, tm_mul(rqs, D23i))
        t33D12_1 = tm_add(tm_mul(t33_1, D12i), tm_mul(M2rqsD23, d12_1))
        r31_1 = tm_add(tm_neg(tm_mul(s3_2, tm_mul(W4, tm_mul(rqs, D23i)))), tm_mul(G1, tm_mul(Xi3, D12i)))
        r31_eff = tm_add(r31_i, tm_mul(tm_mul(M2, Xi3), tm_mul(D12i, hX12)))
        Q13_0z = tm_sub(tm_add(tm_sub(tm_add(tm_mul(M2rqsD23, m1b_1), tm_mul(t33D12_1, m1b_i)), tm_mul(r31_1, r2b_i)), tm_mul(tm_mul(rqs, tm_mul(D23i, r2b_i)), tm_mul(a23_d, tm_mul(W2, M2)))), tm_mul(tm_mul(M2, tm_mul(Xi2, a23_d)), tm_mul(D12i, tm_mul(tm_mul(x22s36, ze), r21_i))))
        Q13_e = tm_add(tm_mul(ze, Q13_0z), tm_mul(r31_eff, r23p_e))
        inv_ze, okz = tm_inv_quad(ze)
        Q12_ez = tm_mul(Q12_e, inv_ze)
        Q13_ez = tm_mul(Q13_e, inv_ze)
        K12_ez = tm_mul(tm_mul(tm_mul(rqs, rqs), tm_pow(hX12, 3)), tm_mul(tm_pow(D12i, 5), tm_mul(Q12_ez, Q12_ez)))
        K13_ez = tm_mul(tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3)), tm_mul(tm_pow(D13i, 5), tm_mul(Q13_ez, Q13_ez)))
        K12_23ez = tm_mul(W4M4, K12_ez)
        K23_23ez = tm_mul(tm_mul(x22s34, hX23), tm_mul(tm_pow(D23i, 5), tm_mul(P23_red, P23_red)))
        F1 = tm_sub(K12_ez, K13_ez)
        F2 = tm_sub(K12_23ez, K23_23ez)

        def row_mat(F):
            c1, c2, c3 = (F.c[1, 0], F.c[2, 0], F.c[3, 0])
            return np.array([[c1.real, c2.real, c3.real, -c3.imag], [c1.imag, c2.imag, c3.imag, c3.real]])
        L = np.vstack([row_mat(F1), row_mat(F2)])
        Y = np.linalg.inv(L)
        q1 = float(np.sum(lean_cAbsHi(F1.c[4:, 0])) + F1.rem[0])
        q2 = float(np.sum(lean_cAbsHi(F2.c[4:, 0])) + F2.rem[0])
        err = 2.0 * (np.abs(Y[:, 0]) + np.abs(Y[:, 1])) * q1 + 2.0 * (np.abs(Y[:, 2]) + np.abs(Y[:, 3])) * q2
        m = float(np.max(err))
        ok_all = bool((okW & ok1s & okQb & okQ & okdq & okz)[0]) and m < 0.5
        return (ok_all, rx, rs, re, round(m, 4))
    for exp in range(14, 24):
        ok_all, rx, rs, re, m = chk(exp)
        if ok_all:
            return dict(ok=True, x2=x2_0, s3=s3_0, ze=[ze_0.real, ze_0.imag], eta=[float(eta_0.real), float(eta_0.imag)], rx=rx, rs=rs, re=re, margin=m, reason='ConjSym (a2=a3, D0_3=conj(D0_2), Q=conj(P)) contradicts hNotIso')
    ok_all, rx, rs, re, m = chk(23)
    return dict(ok=ok_all, x2=x2_0, s3=s3_0, rx=rx, rs=rs, re=re, margin=m)

def eval_B9_WINF_ZETA(lo, hi, s3_ball=None):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    zc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rz = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    ze = tm_var(3, zc, rz.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    Xi = tm_mul(a23, ze)
    out = (tm_lo(Xi) > 1.0 / 16.0) | (tm_lo(ze) > 8.001)
    if s3_ball and s3_ball.get('ok'):
        in_x = (lo[:, 0] >= s3_ball['x2'] - s3_ball['rx'] * 0.98) & (hi[:, 0] <= s3_ball['x2'] + s3_ball['rx'] * 0.98)
        in_s = (lo[:, 1] >= s3_ball['s3'] - s3_ball['rs'] * 0.98) & (hi[:, 1] <= s3_ball['s3'] + s3_ball['rs'] * 0.98)
        if (in_x & in_s).any():
            Mc0 = 1.0 + s3c ** 3 * W0
            qsc_b = np.full(N, -1j, dtype=np.complex128)
            for _ in range(8):
                qsc_b -= (Mc0 * qsc_b ** 3 - W0) / (3 * Mc0 * qsc_b ** 2)
            Qs_b, okQb = tm_root_quad([tm_neg(W), zero, zero, tm_add(one, tm_mul(s3_3, W))], qsc_b, 1.0 / (3 * Mc0 * qsc_b ** 2))
            one_p_s = tm_add(one, s3_2)
            inv_1s, ok1s = tm_inv_quad(one_p_s)
            W3_t = tm_mul(tm_mul(W, W), W)
            M3_t = tm_pow(tm_add(one, tm_mul(s3_3, W)), 3)
            ze_r23_t = tm_mul(tm_sub(tm_mul(s3_4, W3_t), tm_mul(M3_t, Qs_b)), inv_1s)
            x22s34_t = tm_mul(x2_2, s3_4)
            inv_x2s, okxs = tm_inv_quad(x22s34_t)
            eta_t = tm_mul(tm_sub(ze, ze_r23_t), inv_x2s)
            eta0_c = complex(s3_ball['eta'][0], s3_ball['eta'][1])
            in_e = okQb & ok1s & okxs & (tm_hi(tm_sub(eta_t, tm_const(eta0_c, N))) <= s3_ball['re'] * 0.98)
            out = out | in_x & in_s & in_e
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    Xi2 = tm_mul(Xi, Xi)
    Xi3 = tm_mul(Xi2, Xi)
    Xi5 = tm_mul(Xi3, Xi2)
    D12i = tm_sub(one, tm_mul(s3_2, Xi2))
    rqs = tm_add(Xi3, W)
    nrqs = tm_neg(rqs)
    Mc = M.c[0]
    rqsc = rqs.c[0]
    qsc = (rqsc / Mc) ** (1.0 / 3.0)
    YQs = np.where(np.abs(qsc) > 0.0001, 1.0 / (3.0 * Mc * qsc ** 2), 0.0)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    msW2D12i = tm_mul(tm_mul(msum, W2), D12i)
    msM2 = tm_mul(msum, M2)
    s32D12i = tm_mul(s3_2, D12i)
    W2hX12rqs = tm_mul(W2hX12, rqs)
    K12_13_fac = tm_mul(tm_mul(tm_mul(rqs, rqs), tm_pow(hX12, 3)), tm_pow(D12i, 5))
    K13_13_fac = tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3))
    W4M4 = tm_mul(W4, M4)
    ze2hX23 = tm_mul(tm_mul(ze, ze), hX23)
    x2s32_hi = hi[:, 0] * hi[:, 1] ** 2
    Xi_d = tm_mul(x2s32, ze)
    a23_d = x2s32
    all_ok = okW & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r21_i = tm_mul(msW2D12i, Qs2)
        r22p_i = tm_mul(msM2, D13i)
        r23p_z = tm_mul(Qs2, tm_add(tm_mul(one_p_s32, ze), tm_sub(tm_mul(M3, Qs), tm_mul(s3_4, W3))))
        r2b_i = tm_add(tm_mul(s32D12i, Qs2), D13i)
        m13_z = tm_sub(tm_mul(hX12, r23p_z), tm_mul(tm_mul(x22s36, ze), r21_i))
        m23p_z = tm_sub(tm_mul(hX13, r23p_z), tm_mul(tm_mul(x22s34, ze), r22p_i))
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m2b_i = tm_sub(tm_mul(hX13, r2b_i), tm_mul(x22s34, r22p_i))
        m3b_z = tm_sub(tm_mul(ze, r2b_i), r23p_z)
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        r32_i = tm_mul(c13_i, D23i)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), tm_mul(a23, W3)))
        q33_i = tm_mul(t33_i, D13i)
        r32_eff = tm_add(r32_i, tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, hX13)))
        Q12_0z = tm_add(tm_add(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, tm_mul(Xi, Xi_d)), D23i), tm_mul(tm_mul(W3, a23_d), D13i)), r2b_i)), tm_mul(tm_mul(M2, tm_mul(Xi2, a23_d)), tm_mul(D13i, tm_mul(tm_mul(x22s34, ze), r22p_i)))), tm_mul(q33_i, r22p_i))
        Q12_z = tm_sub(tm_mul(tm_mul(x22s34, ze), Q12_0z), tm_mul(r32_eff, r23p_z))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        Q13_z = tm_sub(tm_add(tm_mul(tm_mul(ze, tm_mul(t33_i, D12i)), m1b_i), tm_mul(tm_mul(M2, tm_mul(Xi3, D12i)), m13_z)), tm_mul(r31_i, m3b_z))
        m1b_1 = tm_mul(s3_2, tm_sub(tm_mul(W2, r2b_i), r21_i))
        m2b_1 = tm_sub(tm_mul(M2, r2b_i), r22p_i)
        c13_1 = tm_sub(tm_mul(tm_mul(rqs, Qs2), M4), tm_mul(tm_mul(Xi2, tm_mul(Xi2, Xi_d)), M2hX13))
        d12_1 = tm_neg(tm_mul(s3_2, tm_mul(Xi, Xi_d)))
        d13_1 = tm_neg(tm_mul(Xi, Xi_d))
        h12D13_1 = tm_sub(tm_mul(tm_mul(s3_2, W2), D13i), d13_1)
        t1_red = tm_mul(tm_mul(W2, rqs), tm_add(tm_neg(tm_mul(Qs2, m2b_1)), tm_mul(h12D13_1, m2b_i)))
        rqsQ2M2 = tm_mul(tm_mul(rqs, Qs2), M2)
        c13D12_1 = tm_sub(tm_mul(c13_1, D12i), tm_mul(rqsQ2M2, d12_1))
        t2_red = tm_add(tm_neg(tm_mul(rqsQ2M2, m1b_1)), tm_mul(c13D12_1, m1b_i))
        core_red = tm_sub(tm_add(t1_red, t2_red), tm_mul(tm_mul(rqsQ2M2, r2b_i), tm_mul(a23_d, W2)))
        cTM_z = tm_sub(tm_mul(tm_mul(x22s34, ze), tm_mul(tm_mul(M2, rqs), tm_mul(tm_mul(D12i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D12i), r23p_z))
        W2hX12rqsD13i = tm_mul(W2hX12rqs, D13i)
        Xi_d2 = tm_mul(Xi, Xi_d)
        pM1_red = tm_add(tm_neg(tm_mul(W2hX12rqsD13i, tm_mul(Xi_d2, m23p_z))), tm_mul(tm_mul(s3_2, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, tm_mul(Xi2, tm_mul(Xi2, ze))), r21_i)))
        pM2_red = tm_add(tm_mul(hX12, tm_mul(Xi_d2, cTM_z)), tm_mul(W3, core_red))
        pG_red = tm_add(tm_mul(tm_mul(M2hX13, W), tm_mul(tm_mul(D12i, tm_mul(Xi2, tm_mul(Xi2, ze))), r2b_i)), tm_mul(Xi2, cTM_z))
        P23_red = tm_add(tm_mul(M2, tm_add(pM1_red, pM2_red)), tm_mul(G1, pG_red))
        t33_1 = tm_neg(tm_mul(M2, tm_mul(a23_d, W3)))
        M2rqsD23 = tm_mul(M2, tm_mul(rqs, D23i))
        t33D12_1 = tm_add(tm_mul(t33_1, D12i), tm_mul(M2rqsD23, d12_1))
        r31_1 = tm_add(tm_neg(tm_mul(s3_2, tm_mul(W4, tm_mul(rqs, D23i)))), tm_mul(G1, tm_mul(Xi3, D12i)))
        r31_eff = tm_add(r31_i, tm_mul(tm_mul(M2, Xi3), tm_mul(D12i, hX12)))
        Q13_0z = tm_sub(tm_add(tm_sub(tm_add(tm_mul(M2rqsD23, m1b_1), tm_mul(t33D12_1, m1b_i)), tm_mul(r31_1, r2b_i)), tm_mul(tm_mul(rqs, tm_mul(D23i, r2b_i)), tm_mul(a23_d, tm_mul(W2, M2)))), tm_mul(tm_mul(M2, tm_mul(Xi2, a23_d)), tm_mul(D12i, tm_mul(tm_mul(x22s36, ze), r21_i))))
        K12_13_z = tm_mul(K12_13_fac, tm_mul(Q12_z, Q12_z))
        K13_13_z = tm_mul(K13_13_fac, tm_mul(tm_pow(D13i, 5), tm_mul(Q13_z, Q13_z)))
        K12_23_z = tm_mul(W4M4, K12_13_z)
        K13_23_z = tm_mul(W4M4, K13_13_z)
        K23_23_z = tm_mul(tm_pow(x22s34, 3), tm_mul(tm_mul(ze2hX23, tm_pow(D23i, 5)), tm_mul(P23_red, P23_red)))
        nQ12_lo, nQ12_hi = (tm_lo(Q12_z), tm_hi(Q12_z))
        nQ13_lo, nQ13_hi = (tm_lo(Q13_z), tm_hi(Q13_z))
        nD13_lo, nD13_hi = (tm_lo(D13i), tm_hi(D13i))
        nP23_lo, nP23_hi = (tm_lo(P23_red), tm_hi(P23_red))
        nD23_lo, nD23_hi = (tm_lo(D23i), tm_hi(D23i))
        k12_23_lo = tm_lo(W4M4) * tm_lo(K12_13_fac) * nQ12_lo ** 2
        k12_23_hi = tm_hi(W4M4) * tm_hi(K12_13_fac) * nQ12_hi ** 2
        k23_23_lo = tm_lo(x22s34) ** 3 * tm_lo(ze) ** 2 * tm_lo(hX23) * nD23_lo ** 5 * nP23_lo ** 2
        k23_23_hi = tm_hi(x22s34) ** 3 * tm_hi(ze) ** 2 * tm_hi(hX23) * nD23_hi ** 5 * nP23_hi ** 2
        k1213_mod = (tm_lo(K12_13_fac) * nQ12_lo ** 2 > tm_hi(K13_13_fac) * nD13_hi ** 5 * nQ13_hi ** 2) | (tm_lo(K13_13_fac) * nD13_lo ** 5 * nQ13_lo ** 2 > tm_hi(K12_13_fac) * nQ12_hi ** 2) | (k12_23_lo > k23_23_hi) | (k23_23_lo > k12_23_hi)
        k_dir = tm_nz(tm_sub(K12_13_z, K13_13_z)) | tm_nz(tm_sub(K12_23_z, K23_23_z)) | tm_nz(tm_sub(K13_23_z, K23_23_z)) | k1213_mod
        lhs_fac_lo = tm_lo(W4M4) * tm_lo(K12_13_fac)
        rhs_fac_hi = tm_hi(hX23) * tm_hi(D23i) ** 5 * tm_hi(P23_red) ** 2
        inv_r32, ok_r32 = tm_inv_quad(r32_eff)
        valid_f = ok_r32 & (lhs_fac_lo > 1e-06)
        C_q = np.where(valid_f, np.sqrt(rhs_fac_hi / np.maximum(lhs_fac_lo, 1e-12)) * (1.0 + R_MUL), 1e+30)
        delta_rad = np.where(valid_f, C_q * tm_hi(inv_r32) * x2s32_hi * (1.0 + R_MUL), 1e+30)
        R23ez = tm_mul(Q12_0z, inv_r32)
        R23ez = TM2(R23ez.c.copy(), R23ez.rem + np.where(valid_f & (delta_rad < 1000000.0), delta_rad, 0.0))
        Q13ez = tm_add(Q13_0z, tm_mul(r31_eff, R23ez))
        A13z = tm_mul(tm_mul(W4M4, tm_mul(W2, tm_pow(hX13, 3))), tm_mul(tm_pow(D13i, 5), tm_mul(Q13ez, Q13ez)))
        A23z = tm_mul(tm_mul(hX23, tm_pow(D23i, 5)), tm_mul(P23_red, P23_red))
        k_opp = valid_f & (delta_rad < 1000000.0) & (tm_re_hi(tm_mul(A13z, TM2(np.conj(A23z.c), A23z.rem.copy()))) < 0.0)
        F12 = K12_13_fac
        F13 = tm_mul(K13_13_fac, tm_pow(D13i, 5))
        Aq = tm_sub(tm_mul(F12, tm_mul(r32_eff, r32_eff)), tm_mul(F13, tm_mul(r31_eff, r31_eff)))
        Bq = tm_neg(tm_sc(tm_add(tm_mul(F12, tm_mul(Q12_0z, r32_eff)), tm_mul(F13, tm_mul(Q13_0z, r31_eff))), 2.0))
        Cq = tm_sub(tm_mul(F12, tm_mul(Q12_0z, Q12_0z)), tm_mul(F13, tm_mul(Q13_0z, Q13_0z)))
        A2 = tm_mul(W4M4, tm_mul(F12, tm_mul(r32_eff, r32_eff)))
        B2 = tm_neg(tm_sc(tm_mul(W4M4, tm_mul(F12, tm_mul(Q12_0z, r32_eff))), 2.0))
        C2 = tm_sub(tm_mul(W4M4, tm_mul(F12, tm_mul(Q12_0z, Q12_0z))), tm_mul(x22s34, A23z))
        ac = tm_sub(tm_mul(Aq, C2), tm_mul(A2, Cq))
        ab = tm_sub(tm_mul(Aq, B2), tm_mul(A2, Bq))
        bc = tm_sub(tm_mul(Bq, C2), tm_mul(B2, Cq))
        k_resR = tm_nz(tm_sub(tm_mul(ac, ac), tm_mul(ab, bc)))
        all_ok = all_ok & (k_dir | k_opp | k_resR)
    return out | all_ok

def _p_add(a, b):
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        if i < len(a) and i < len(b):
            out.append(tm_add(a[i], b[i]))
        elif i < len(a):
            out.append(a[i])
        else:
            out.append(b[i])
    return out

def _p_sub(a, b):
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        if i < len(a) and i < len(b):
            out.append(tm_sub(a[i], b[i]))
        elif i < len(a):
            out.append(a[i])
        else:
            out.append(tm_neg(b[i]))
    return out

def _p_neg(a):
    return [tm_neg(x) for x in a]

def _p_tm_mul(t, a):
    return [tm_mul(t, x) for x in a]

def _p_mul(a, b, zero):
    out = [None] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai is zero:
            continue
        for j, bj in enumerate(b):
            if bj is zero:
                continue
            prod = tm_mul(ai, bj)
            out[i + j] = prod if out[i + j] is None else tm_add(out[i + j], prod)
    return [zero if x is None else x for x in out]

def _p_eval_disk(poly, qsr):
    rem = poly[0].rem.copy()
    qp = np.ones_like(qsr)
    for k in range(1, len(poly)):
        qp = qp * qsr
        rem = rem + tm_hi(poly[k]) * qp
    return TM2(poly[0].c.copy(), rem)

def _tm_slice(t, mask):
    return TM2(t.c[:, mask], t.rem[mask])

def build_u_corner_v3(lo, hi):
    N = lo.shape[0]
    urc = (lo[:, 0] + hi[:, 0]) / 2
    rur = (hi[:, 0] - lo[:, 0]) / 2
    uic = (lo[:, 1] + hi[:, 1]) / 2
    rui = (hi[:, 1] - lo[:, 1]) / 2
    ur = tm_var(1, urc.astype(complex), rur.astype(complex))
    ui = tm_var(2, uic.astype(complex), rui.astype(complex))
    one = tm_const(1.0, N)
    u = tm_add(ur, tm_mul(tm_const(1j, N), ui))
    R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
    R2 = tm_mul(R, R)
    num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
    den_x2 = tm_sub(R2, ur)
    inv_den, ok1 = tm_inv_quad(den_x2)
    x2 = tm_mul(num_x2, inv_den)
    inv_num, ok2 = tm_inv_quad(num_x2)
    mu2 = tm_mul(den_x2, inv_num)
    u2 = tm_mul(u, u)
    inv_u2, ok3 = tm_inv_quad(u2)
    one_p = tm_add(one, tm_mul(mu2, u))
    mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
    mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
    mu2_3 = tm_pow(mu2, 3)
    early_out = ok1 & ((tm_re_hi(x2) < X2_MIN) | (tm_re_lo(x2) > 1.0) | (tm_re_lo(tm_sub(R, tm_mul(x2, x2))) > 0.0)) | ok1 & ok2 & ok3 & ((tm_re_hi(tm_sub(mu3_3_r, mu2_3)) < 0.0) | (tm_re_lo(tm_sub(mu3_3_r, tm_sc(mu2_3, (1.0 / X3_MIN) ** 3))) > 0.0) | (tm_re_hi(mu3_3_r) < 1.0))
    mu3, ok4 = tm_cbrt_quad(mu3_3_r)
    inv_mu3, ok5 = tm_inv_quad(mu3)
    x3 = tm_mul(mu2, inv_mu3)
    s33W = tm_mul(u, mu2)
    M = tm_add(one, s33W)
    M2 = tm_mul(M, M)
    M3 = tm_mul(M2, M)
    M4 = tm_mul(M2, M2)
    u3 = tm_mul(u2, u)
    u4 = tm_mul(u2, u2)
    mu2_2 = tm_mul(mu2, mu2)
    mu3_2 = tm_mul(mu3, mu3)
    s32W2 = tm_mul(u2, mu3_2)
    s36W2 = tm_mul(u2, mu2_2)
    W2 = tm_mul(u2, tm_mul(mu3_3_r, x2))
    W4 = tm_mul(W2, W2)
    inv_mu3_2 = tm_mul(inv_mu3, inv_mu3)
    a23 = tm_mul(inv_mu3_2, inv_mu3)
    x2s32 = inv_mu3
    x22s34 = inv_mu3_2
    hX12 = tm_sub(u2, one)
    hX13 = tm_sub(tm_mul(inv_mu3_2, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, x3)
    msum = tm_add(x2s32, one_p_s32)
    x24s38W4M4 = tm_mul(tm_mul(u4, tm_mul(mu3_2, tm_mul(x2, x2))), M4)
    return dict(N=N, one=one, u=u, u2=u2, u3=u3, x2=x2, x3=x3, s33W=s33W, M=M, M2=M2, M3=M3, M4=M4, W2=W2, W4=W4, s32W2=s32W2, s36W2=s36W2, a23=a23, x2s32=x2s32, x22s34=x22s34, hX12=hX12, hX13=hX13, hX23=hX23, one_p_s32=one_p_s32, msum=msum, x24s38W4M4=x24s38W4M4, early_out=early_out, ok_base=ok1 & ok2 & ok3 & ok4 & ok5)

def eval_B6_WMID_outer_v3(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Pic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rPi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    Pi = tm_var(3, Pic, rPi.astype(complex))
    one = tm_const(1.0, N)
    inv_Pi, okPi = tm_inv_quad(Pi)
    Z = tm_mul(s3, inv_Pi)
    out = (tm_lo(Pi) > 1.0001) | (tm_hi(Pi) < 1.0 / 8.0) | (tm_lo(Z) > 0.5001) | (tm_hi(tm_sub(Pi, one)) < 1.0 / 18.0)
    if out.all():
        return out
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    hX12 = tm_sub(tm_mul(tm_mul(x2_2, s3_6), W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    msum = tm_add(x2s32, tm_add(one, s3_2))
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    Pi2 = tm_mul(Pi, Pi)
    Pi3 = tm_mul(Pi2, Pi)
    Pi6 = tm_mul(Pi3, Pi3)
    Z2 = tm_mul(Z, Z)
    Z3 = tm_mul(Z2, Z)
    D12m = tm_sub(one, Pi2)
    rq = tm_add(one, tm_mul(Z3, W))
    b3c = s3c ** 3
    Mc = 1.0 + b3c * W0
    Zc = s3c / np.where(np.abs(Pic) > 1e-06, Pic, 1.0)
    dQm0 = W0 * (1.0 - Pic ** 3) / (3.0 * Mc)
    for _ in range(10):
        f = Mc * (3 * dQm0 + 3 * Zc ** 3 * dQm0 ** 2 + Zc ** 6 * dQm0 ** 3) - W0 * (1.0 - Pic ** 3)
        fp = Mc * (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2)
        dQm0 -= f / np.where(np.abs(fp) > 1e-12, fp, 1.0)
    YdQ = 1.0 / (Mc * (3 + 6 * Zc ** 3 * dQm0 + 3 * Zc ** 6 * dQm0 ** 2))
    dQm, okQ = tm_root_quad([tm_neg(tm_mul(W, tm_sub(one, Pi3))), tm_sc(M, 3.0), tm_sc(tm_mul(M, Z3), 3.0), tm_mul(M, tm_mul(Z3, Z3))], dQm0, YdQ)
    Q0 = tm_add(one, tm_mul(Z3, dQm))
    p3m = tm_mul(a23, tm_mul(Z3, W3))
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), tm_mul(W4, M4))
    inv_Pi2 = tm_mul(inv_Pi, inv_Pi)
    inv_Pi3 = tm_mul(inv_Pi2, inv_Pi)
    all_ok = okPi & okW & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_n = tm_mul(dQm, tm_add(Q, one))
            D13 = tm_mul(Z3, D13_n)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m2b_m = tm_sub(tm_mul(hX13, r2b_m), tm_mul(x22s34, r22p_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_mn = tm_mul(tm_add(tm_mul(W, Q2), D13_n), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            Q12_mn = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(W, D23m), tm_mul(tm_mul(a23, W3), D13)), r2b_m)), tm_mul(M2, tm_mul(D13_n, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13_n), r22p_m))), tm_mul(tm_mul(c13_mn, D23m), r23p_m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            cTM_mn = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13_n), r22p_m)), tm_mul(tm_mul(c13_mn, D12m), r23p_m))
            partM_mn = tm_sub(tm_add(tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13_n, m23p_m))), tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12m, Pi2), r21_m))), tm_mul(hX12, cTM_mn)), tm_mul(p3m, tm_neg(tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13_n, m2b_m)), tm_mul(tm_mul(c13_mn, D12m), m1b_m)))))
            partG_mn = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(D12m, r2b_m)), tm_mul(x22s34, cTM_mn))
            P23_mn = tm_add(tm_mul(M2, partM_mn), tm_mul(G1, partG_mn))
            K12_mn = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12m, 5), tm_mul(Q12_mn, Q12_mn)))
            K13_mn = tm_mul(tm_mul(tm_mul(Pi6, W2), tm_pow(hX13, 3)), tm_mul(tm_pow(D13, 5), tm_mul(Q13_m, Q13_m)))
            K12_23 = tm_mul(tm_mul(x24s38W4M4, tm_mul(Pi6, Pi2)), K12_mn)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23m, 5)), tm_mul(P23_mn, P23_mn))
            k12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12m) ** 5 * tm_lo(Q12_mn) ** 2
            k12_hi = tm_hi(rq) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12m) ** 5 * tm_hi(Q12_mn) ** 2
            k13_lo = tm_lo(Pi) ** 6 * tm_lo(W2) * tm_lo(hX13) ** 3 * tm_lo(D13) ** 5 * tm_lo(Q13_m) ** 2
            k13_hi = tm_hi(Pi) ** 6 * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(D13) ** 5 * tm_hi(Q13_m) ** 2
            k23_lo = tm_lo(hX23) * tm_lo(D23m) ** 5 * tm_lo(P23_mn) ** 2
            k23_hi = tm_hi(hX23) * tm_hi(D23m) ** 5 * tm_hi(P23_mn) ** 2
            fac23_lo = tm_lo(x24s38W4M4) * tm_lo(Pi) ** 8
            fac23_hi = tm_hi(x24s38W4M4) * tm_hi(Pi) ** 8
            k_mod = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (fac23_lo * k12_lo > k23_hi) | (k23_lo > fac23_hi * k12_hi)
            c12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(Q12_mn) ** 2
            c13_hi = tm_hi(Pi) ** 6 * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(Q13_m) ** 2
            c23_lo = tm_lo(hX23) * tm_lo(P23_mn) ** 2
            k_tri = tm_nz(D13_n) & (c12_lo > 32.0 * c13_hi) & (c23_lo > 32.0 * fac23_hi * c13_hi)
            s3_9 = tm_mul(s3_6, s3_3)
            w2p1_s2 = tm_neg(tm_mul(tm_mul(s3, W), tm_add(tm_add(tm_const(2.0, N), tm_mul(tm_add(tm_mul(x2_3, s3_3), s3_3), W)), tm_add(tm_sc(tm_mul(tm_mul(x2_3, s3_6), W2), 2.0), tm_mul(tm_mul(x2_3, s3_9), W3)))))
            one_m_s2 = tm_sub(tm_sub(w2p1_s2, tm_mul(tm_mul(x2_2, s3_4), W4)), tm_mul(tm_mul(W3, hX12), tm_mul(s3, inv_Pi3)))
            D23_m_s2 = tm_add(tm_mul(tm_mul(s3, inv_Pi), D13_n), tm_mul(D12m, tm_sub(tm_mul(tm_mul(s3, W), tm_add(tm_const(2.0, N), s33W)), tm_mul(tm_mul(M2, x2_2), tm_mul(s3_4, W2)))))
            r2b_s2 = tm_add(tm_mul(Q2, D12m), tm_mul(tm_mul(s3, inv_Pi3), D13_n))
            r22p_s2 = tm_mul(tm_mul(msum, M2), tm_mul(tm_mul(s3, inv_Pi3), D13_n))
            r21_s2 = tm_mul(tm_mul(msum, inv_Pi2), tm_mul(W2, tm_mul(Q2, D12m)))
            G1_s2 = tm_mul(tm_mul(x2, M2), W2hX12)
            p3m_s2 = tm_mul(tm_mul(x2_3, s3_4), tm_mul(Z3, W3))
            Diff_s2 = tm_sub(tm_sub(tm_add(tm_add(tm_add(tm_mul(tm_mul(M2, D13_n), tm_mul(m23p_m, one_m_s2)), tm_mul(tm_mul(c13_mn, r23p_m), D23_m_s2)), tm_add(tm_mul(tm_mul(M2, hX12), tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13_n), r22p_s2))), tm_mul(tm_mul(M2, x22s34), tm_mul(tm_mul(M2hX13, W), tm_mul(tm_mul(D12m, Pi2), r21_s2))))), tm_add(tm_mul(tm_mul(M2, p3m_s2), tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13_n, m2b_m)), tm_mul(tm_mul(c13_mn, D12m), m1b_m))), tm_mul(G1_s2, partG_mn))), tm_mul(M2hX13, tm_mul(tm_add(tm_mul(W, D23m), tm_mul(tm_mul(a23, W3), D13)), r2b_s2))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13_n), r22p_s2)))
            den23_lo = tm_lo(hX23) * tm_lo(D23m) ** 5
            num12_hi = fac23_hi * tm_hi(rq) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12m) ** 5
            alpha_hi = np.where(den23_lo > 1e-12, np.sqrt(num12_hi / np.maximum(den23_lo, 1e-12)) * (1.0 + R_MUL), 1e+30)
            lhs_d = tm_lo(Diff_s2) ** 2 * tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12m) ** 5
            rhs_d = (1.0 + alpha_hi) ** 2 * hi[:, 1] ** 11 * tm_hi(inv_Pi) ** 9 * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(D13_n) ** 5 * tm_hi(Q13_m) ** 2
            k_diff = (den23_lo > 1e-12) & (lhs_d > rhs_d * (1.0 + 1e-09))
            killed = k_mod | k_tri | k_diff | tm_nz(tm_sub(K12_mn, K13_mn)) | tm_nz(tm_sub(K12_23, K23_23))
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23m = tm_sub(tm_mul(Q2, Pi2), one)
            r21_m = tm_mul(tm_mul(tm_mul(msum, Z2), W2), tm_mul(Q2, D12m))
            r22p_m = tm_mul(tm_mul(msum, M2), D13)
            r23p_m = tm_mul(Q2, tm_add(tm_sub(tm_add(one, s3_2), tm_mul(tm_mul(a23, Z), tm_mul(s3_4, W3))), tm_mul(tm_mul(a23, M3), Q)))
            r2b_m = tm_add(tm_mul(tm_mul(Z2, Pi2), tm_mul(Q2, D12m)), D13)
            m13_m = tm_sub(tm_mul(hX12, r23p_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m23p_m = tm_sub(tm_mul(hX13, r23p_m), tm_mul(x22s34, r22p_m))
            m1b_m = tm_sub(tm_mul(hX12, r2b_m), tm_mul(tm_mul(x22s34, Pi2), r21_m))
            m2b_m = tm_sub(tm_mul(hX13, r2b_m), tm_mul(x22s34, r22p_m))
            m3b_m = tm_sub(r2b_m, r23p_m)
            c13_m = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            t33_m = tm_mul(M2, tm_sub(tm_mul(rq, D23m), p3m))
            Q12_m = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(Z3, W), D23m), tm_mul(p3m, D13)), r2b_m)), tm_mul(M2, tm_mul(D13, m23p_m))), tm_mul(x22s34, tm_mul(tm_mul(t33_m, D13), r22p_m))), tm_mul(tm_mul(c13_m, D23m), r23p_m))
            r31_m = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), D23m)), tm_mul(tm_mul(x22s34, G1), D12m))
            Q13_m = tm_sub(tm_mul(tm_mul(t33_m, D12m), m1b_m), tm_sub(tm_mul(r31_m, m3b_m), tm_mul(tm_mul(M2, D12m), m13_m)))
            cTM_m = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12m, D13), r22p_m)), tm_mul(tm_mul(c13_m, D12m), r23p_m))
            partM_m = tm_sub(tm_add(tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13, m23p_m))), tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(Z3, tm_mul(D12m, Pi2)), r21_m))), tm_mul(hX12, cTM_m)), tm_mul(p3m, tm_neg(tm_add(tm_mul(tm_mul(W2hX12, rq), tm_mul(D13, m2b_m)), tm_mul(tm_mul(c13_m, D12m), m1b_m)))))
            partG_m = tm_add(tm_mul(tm_mul(x22s34, tm_mul(M2hX13, W)), tm_mul(tm_mul(Z3, D12m), r2b_m)), tm_mul(x22s34, cTM_m))
            P23_m = tm_add(tm_mul(M2, partM_m), tm_mul(G1, partG_m))
            k12_lo = tm_lo(rq) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12m) ** 5 * tm_lo(Q12_m) ** 2
            k12_hi = tm_hi(rq) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12m) ** 5 * tm_hi(Q12_m) ** 2
            k13_lo = tm_lo(Z3) ** 2 * tm_lo(Pi) ** 6 * tm_lo(W2) * tm_lo(hX13) ** 3 * tm_lo(D13) ** 5 * tm_lo(Q13_m) ** 2
            k13_hi = tm_hi(Z3) ** 2 * tm_hi(Pi) ** 6 * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(D13) ** 5 * tm_hi(Q13_m) ** 2
            k23_lo = tm_lo(hX23) * tm_lo(D23m) ** 5 * tm_lo(P23_m) ** 2
            k23_hi = tm_hi(hX23) * tm_hi(D23m) ** 5 * tm_hi(P23_m) ** 2
            fac23_lo = tm_lo(x24s38W4M4) * tm_lo(Pi) ** 8
            fac23_hi = tm_hi(x24s38W4M4) * tm_hi(Pi) ** 8
            k_mod = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (fac23_lo * k12_lo > k23_hi) | (k23_lo > fac23_hi * k12_hi)
            K12_m = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12m, 5), tm_mul(Q12_m, Q12_m)))
            K13_m = tm_mul(tm_mul(tm_mul(tm_mul(Z3, Z3), tm_mul(Pi6, W2)), tm_pow(hX13, 3)), tm_mul(tm_pow(D13, 5), tm_mul(Q13_m, Q13_m)))
            K12_23 = tm_mul(tm_mul(x24s38W4M4, tm_mul(Pi6, Pi2)), K12_m)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23m, 5)), tm_mul(P23_m, P23_m))
            killed = k_mod | tm_nz(tm_sub(K12_m, K13_m)) | tm_nz(tm_sub(K12_23, K23_23))
        all_ok = all_ok & killed
    return out | all_ok

def _eval_B7_rankdrop_fb(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Xic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rXi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    Xi = tm_var(3, Xic, rXi.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    s3Xi = tm_mul(s3, Xi)
    P, okP = tm_inv_quad(s3Xi)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    s32W2 = tm_mul(s3_2, W2)
    s36W2 = tm_mul(s3_6, W2)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, s32W2)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    P6 = tm_mul(P3, P3)
    D12 = tm_sub(P2, one)
    rq = tm_add(one, tm_mul(s33W, P3))
    nrq = tm_neg(rq)
    u3 = tm_mul(a23, tm_mul(s3_3, W3))
    p3 = tm_mul(u3, P3)
    u3x3_P = tm_mul(tm_mul(u3, s3_2), P)
    Mc = M.c[0]
    rqc = rq.c[0]
    q_c = (rqc / Mc) ** (1.0 / 3.0)
    YQ = np.where(np.abs(q_c) > 0.0001, 1.0 / (3.0 * Mc * q_c ** 2), 0.0)
    Q0, okQ = tm_root_quad([nrq, zero, zero, M], q_c, YQ)
    Q_list = [Q0, tm_mul_unit(OM1, Q0), tm_mul_unit(OM2, Q0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    C12_c = tm_mul(tm_neg(tm_mul(W2hX12, rq)), P2)
    M2rq = tm_mul(M2, rq)
    P2M2p3 = tm_mul(tm_mul(P2, M2), p3)
    R21_c = tm_mul(tm_mul(msum, s32W2), D12)
    msM2 = tm_mul(msum, M2)
    R23_0 = tm_sub(one_p_s32, u3x3_P)
    R23_q = tm_mul(a23, M3)
    s32D12 = tm_mul(s3_2, D12)
    all_ok = okP & okW & okQ
    for b in range(3):
        Q = Q_list[b]
        Q2 = tm_mul(Q, Q)
        Q6 = tm_pow(Q2, 3)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(R21_c, Q2)
        r2_2 = tm_mul(P2, tm_mul(msM2, D13))
        r2_3 = tm_mul(P2, tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q))))
        r2_b = tm_add(tm_mul(s32D12, Q2), tm_mul(P2, D13))
        m12 = tm_sub(tm_mul(hX12, r2_2), tm_mul(hX13, r2_1))
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
        k_r13 = eval_R13_S_kill(hX12, hX13, hX23, x22s34, M2, W2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, C12_c, c13_d12, t33)
        k_resT = eval_resT_rig(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, m12)
        k_T0 = eval_T0_split_kill(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, Q2, Q6, D12, D13, D23, r2_1, r2_2, r2_3, r2_b, T_rad=0.05)
        all_ok = all_ok & (k_r13 | k_resT | k_T0)
    return all_ok

def eval_B7_WINF_BULK_v3(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    Xic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rXi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    Xi = tm_var(3, Xic, rXi.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    s3Xi = tm_mul(s3, Xi)
    out = (tm_lo(Xi) > 2.001) | (tm_hi(Xi) < 1.0 / 16.0 - 1e-05) | (tm_lo(s3Xi) > 1.0001) | (tm_hi(tm_sub(s3Xi, one)) < 1.0 / 18.0)
    if out.all():
        return out
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    W4 = tm_mul(W2, W2)
    M4 = tm_mul(M2, M2)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    hX23 = tm_sub(M2, tm_mul(s3_2, W2))
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    Xi2 = tm_mul(Xi, Xi)
    Xi3 = tm_mul(Xi2, Xi)
    Xi5 = tm_mul(Xi3, Xi2)
    D12i = tm_sub(one, tm_mul(s3_2, Xi2))
    rqs = tm_add(Xi3, W)
    nrqs = tm_neg(rqs)
    rqs_hi = tm_hi(rqs)
    M_lo = tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * (1.0 + R_MUL), 1e+30)
    cand_q0 = ~out & okW & (qsr < 0.55)
    q0_kill = np.zeros(N, dtype=bool)
    if cand_q0.any():
        m = cand_q0
        ns = int(m.sum())
        o1 = tm_const(1.0, ns)
        z0 = tm_const(0.0, ns)
        qs = qsr[m]
        Ms = _tm_slice(M, m)
        M2s = _tm_slice(M2, m)
        M3s = _tm_slice(M3, m)
        M4s = _tm_slice(M4, m)
        Ws = _tm_slice(W, m)
        W2s = _tm_slice(W2, m)
        W3s = _tm_slice(W3, m)
        W4s = _tm_slice(W4, m)
        s32s = _tm_slice(s3_2, m)
        s34s = _tm_slice(s3_4, m)
        a23s = _tm_slice(a23, m)
        x2s32s = _tm_slice(x2s32, m)
        x22s34s = _tm_slice(x22s34, m)
        x22s36s = _tm_slice(x22s36, m)
        h12 = _tm_slice(hX12, m)
        h13 = _tm_slice(hX13, m)
        h23 = _tm_slice(hX23, m)
        o1s32 = _tm_slice(one_p_s32, m)
        ms = _tm_slice(msum, m)
        Xis = _tm_slice(Xi, m)
        Xi2s = _tm_slice(Xi2, m)
        Xi3s = _tm_slice(Xi3, m)
        Xi5s = _tm_slice(Xi5, m)
        D12s = _tm_slice(D12i, m)
        M2h13 = tm_mul(M2s, h13)
        W2h12 = tm_mul(W2s, h12)
        G1s = tm_mul(tm_mul(x2s32s, M2s), W2h12)
        rqs_p = [z0, z0, z0, Ms]
        D13_p = [tm_neg(Xi2s), z0, o1]
        D23_p = [tm_neg(o1), z0, s32s]
        r21_q2 = tm_mul(tm_mul(ms, W2s), D12s)
        r22_p = _p_tm_mul(tm_mul(ms, M2s), D13_p)
        r23_q2 = [tm_sub(tm_mul(o1s32, Xis), tm_mul(a23s, tm_mul(s34s, W3s))), tm_mul(a23s, M3s)]
        r23_p = [z0, z0, r23_q2[0], r23_q2[1]]
        r2b_p = [tm_neg(Xi2s), z0, tm_add(tm_mul(s32s, D12s), o1)]
        m2b_p = _p_sub(_p_tm_mul(h13, r2b_p), _p_tm_mul(x22s34s, r22_p))
        m23_p = _p_sub(_p_tm_mul(h13, r23_p), _p_tm_mul(tm_mul(x22s34s, Xis), r22_p))
        c13_p = _p_tm_mul(M2h13, [tm_neg(Xi5s), z0, z0, z0, z0, Ms])
        t33_p = _p_tm_mul(M2s, _p_sub(_p_mul(rqs_p, D23_p, z0), [tm_mul(a23s, W3s)]))
        Q12_p = _p_sub(_p_add(_p_sub(_p_mul(_p_tm_mul(M2h13, _p_add(_p_tm_mul(tm_mul(Ws, Xi3s), D23_p), _p_tm_mul(tm_mul(a23s, tm_mul(W3s, Xis)), D13_p))), r2b_p, z0), _p_mul(_p_tm_mul(tm_mul(M2s, Xi3s), D13_p), m23_p, z0)), _p_mul(_p_tm_mul(tm_mul(x22s34s, Xis), _p_mul(t33_p, D13_p, z0)), r22_p, z0)), _p_mul(_p_mul(c13_p, D23_p, z0), r23_p, z0))
        MQs_p = [z0, Ms]
        MQs3_p = [z0, z0, z0, Ms]
        cTM_q2_p = _p_sub(_p_mul(_p_tm_mul(tm_mul(tm_mul(x22s34s, Xis), tm_mul(M2s, D12s)), _p_mul(MQs_p, D13_p, z0)), r22_p, z0), _p_mul(_p_tm_mul(D12s, c13_p), r23_q2, z0))
        W2h12MQsD13 = _p_tm_mul(W2h12, _p_mul(MQs_p, D13_p, z0))
        pM_q2_p = _p_add(_p_add(_p_neg(_p_mul(W2h12MQsD13, _p_tm_mul(Xi2s, m23_p), z0)), [tm_mul(tm_mul(x22s36s, tm_mul(M2h13, Ws)), tm_mul(tm_mul(D12s, Xi5s), r21_q2))]), _p_add(_p_tm_mul(tm_mul(h12, Xi2s), cTM_q2_p), _p_tm_mul(tm_mul(a23s, W3s), _p_sub(_p_add(_p_mul(W2h12MQsD13, m2b_p, z0), _p_mul(_p_tm_mul(tm_mul(M2h13, tm_mul(h12, D12s)), MQs3_p), r2b_p, z0)), _p_tm_mul(tm_mul(tm_mul(D12s, x22s36s), r21_q2), c13_p)))))
        P23_q2_p = _p_add(_p_tm_mul(M2s, pM_q2_p), _p_tm_mul(tm_mul(G1s, tm_mul(x22s34s, Xi2s)), cTM_q2_p))
        P23_enc = _p_eval_disk(P23_q2_p, qs)
        Q12_enc = _p_eval_disk(Q12_p, qs)
        D23_lo = np.maximum(1.0 - tm_hi(s32s) * qs ** 2, 0.0)
        k23_q4_lo = tm_lo(Xis) ** 2 * tm_lo(h23) * D23_lo ** 5 * tm_lo(P23_enc) ** 2
        k12_q4_hi = tm_hi(x22s34s) ** 2 * tm_hi(W4s) * tm_hi(M4s) * tm_hi(M2s) * qs ** 2 * tm_hi(h12) ** 3 * tm_hi(D12s) ** 5 * tm_hi(Q12_enc) ** 2
        q0_kill[m] = k23_q4_lo > k12_q4_hi
    res = out | q0_kill
    if res.all():
        return res
    Mc = M.c[0]
    rqsc = rqs.c[0]
    qsc = (rqsc / Mc) ** (1.0 / 3.0)
    YQs = np.where(np.abs(qsc) > 0.0001, 1.0 / (3.0 * Mc * qsc ** 2), 0.0)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    W2hX12rqs = tm_mul(W2hX12, rqs)
    W4M4 = tm_mul(W4, M4)
    hX12_3_D12i_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12i, 5))
    K12_13_fac = tm_mul(tm_mul(rqs, rqs), hX12_3_D12i_5)
    K13_13_fac = tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3))
    x24s38W4M4 = tm_mul(tm_mul(x22s34, x22s34), W4M4)
    x24M2 = tm_mul(x24s38W4M4, M2)
    r21_q2 = tm_mul(tm_mul(msum, W2), D12i)
    a23W3 = tm_mul(a23, W3)
    W2Xi2 = tm_mul(W2, Xi2)
    all_ok = okW & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        Qs3 = tm_mul(Qs2, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r21_i = tm_mul(r21_q2, Qs2)
        r22p_i = tm_mul(tm_mul(msum, M2), D13i)
        r23_q2 = tm_add(tm_mul(one_p_s32, Xi), tm_mul(a23, tm_sub(tm_mul(M3, Qs), tm_mul(s3_4, W3))))
        r23p_i = tm_mul(Qs2, r23_q2)
        r2b_i = tm_add(tm_mul(tm_mul(s3_2, D12i), Qs2), D13i)
        m12_i = tm_sub(tm_mul(hX12, r22p_i), tm_mul(tm_mul(s3_2, hX13), r21_i))
        m13_i = tm_sub(tm_mul(hX12, r23p_i), tm_mul(tm_mul(x22s36, Xi), r21_i))
        m23p_i = tm_sub(tm_mul(hX13, r23p_i), tm_mul(tm_mul(x22s34, Xi), r22p_i))
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m2b_i = tm_sub(tm_mul(hX13, r2b_i), tm_mul(x22s34, r22p_i))
        m3b_i = tm_sub(tm_mul(Xi, r2b_i), r23p_i)
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), a23W3))
        Q12_i = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, Xi3), D23i), tm_mul(tm_mul(a23W3, Xi), D13i)), r2b_i)), tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, m23p_i))), tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(t33_i, D13i), r22p_i))), tm_mul(tm_mul(c13_i, D23i), r23p_i))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        Q13_i = tm_sub(tm_add(tm_mul(tm_mul(Xi, tm_mul(t33_i, D12i)), m1b_i), tm_mul(tm_mul(M2, tm_mul(Xi3, D12i)), m13_i)), tm_mul(r31_i, m3b_i))
        MQs = tm_mul(M, Qs)
        MQsD13 = tm_mul(MQs, D13i)
        cTM_q2 = tm_sub(tm_mul(tm_mul(x22s34, Xi), tm_mul(tm_mul(M2, D12i), tm_mul(MQsD13, r22p_i))), tm_mul(tm_mul(c13_i, D12i), r23_q2))
        W2hX12MQsD13 = tm_mul(W2hX12, MQsD13)
        pM_q2 = tm_add(tm_add(tm_neg(tm_mul(W2hX12MQsD13, tm_mul(Xi2, m23p_i))), tm_mul(tm_mul(x22s36, tm_mul(M2hX13, W)), tm_mul(tm_mul(D12i, Xi5), r21_q2))), tm_add(tm_mul(hX12, tm_mul(Xi2, cTM_q2)), tm_mul(a23W3, tm_sub(tm_add(tm_mul(W2hX12MQsD13, m2b_i), tm_mul(tm_mul(tm_mul(M, Qs3), M2hX13), tm_mul(tm_mul(hX12, D12i), r2b_i))), tm_mul(tm_mul(c13_i, D12i), tm_mul(x22s36, r21_q2))))))
        P23_q2 = tm_add(tm_mul(M2, pM_q2), tm_mul(tm_mul(G1, tm_mul(x22s34, Xi2)), cTM_q2))
        Q12_sq = tm_mul(Q12_i, Q12_i)
        K12_13 = tm_mul(K12_13_fac, Q12_sq)
        K13_13 = tm_mul(K13_13_fac, tm_mul(tm_pow(D13i, 5), tm_mul(Q13_i, Q13_i)))
        K12_q4 = tm_mul(tm_mul(x24M2, Qs2), tm_mul(hX12_3_D12i_5, Q12_sq))
        K23_q4 = tm_mul(tm_mul(Xi2, tm_mul(hX23, tm_pow(D23i, 5))), tm_mul(P23_q2, P23_q2))
        k12_lo = tm_lo(rqs) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12i) ** 5 * tm_lo(Q12_i) ** 2
        k12_hi = tm_hi(rqs) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12i) ** 5 * tm_hi(Q12_i) ** 2
        k13_lo = tm_lo(s3_6) * tm_lo(W2) * tm_lo(hX13) ** 3 * tm_lo(D13i) ** 5 * tm_lo(Q13_i) ** 2
        k13_hi = tm_hi(s3_6) * tm_hi(W2) * tm_hi(hX13) ** 3 * tm_hi(D13i) ** 5 * tm_hi(Q13_i) ** 2
        k12q4_lo = tm_lo(x24M2) * tm_lo(Qs) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12i) ** 5 * tm_lo(Q12_i) ** 2
        k12q4_hi = tm_hi(x24M2) * tm_hi(Qs) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12i) ** 5 * tm_hi(Q12_i) ** 2
        k23q4_lo = tm_lo(Xi) ** 2 * tm_lo(hX23) * tm_lo(D23i) ** 5 * tm_lo(P23_q2) ** 2
        k23q4_hi = tm_hi(Xi) ** 2 * tm_hi(hX23) * tm_hi(D23i) ** 5 * tm_hi(P23_q2) ** 2
        k_mod = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (k12q4_lo > k23q4_hi) | (k23q4_lo > k12q4_hi)
        D12iD13i = tm_mul(D12i, D13i)
        x22Xi3D12D13 = tm_mul(tm_mul(x22s34, Xi3), D12iD13i)
        T_num_i = tm_sub(tm_sub(tm_mul(tm_add(tm_neg(tm_mul(W2hX12rqs, tm_mul(D13i, D23i))), tm_mul(G1, x22Xi3D12D13)), m2b_i), tm_mul(tm_mul(c13_i, tm_mul(D12i, D23i)), m1b_i)), tm_mul(tm_mul(M2, x22Xi3D12D13), m12_i))
        A_m1 = tm_mul(hX12_3_D12i_5, Q12_sq)
        B_m1 = tm_mul(W2Xi2, tm_mul(T_num_i, T_num_i))
        all_ok = all_ok & (k_mod | tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_q4, K23_q4)) | m1_reality_kill(A_m1, B_m1))
    res = res | all_ok
    wmax = np.max(hi - lo, axis=1)
    need_fb = ~res & (tm_lo(s3Xi) > 0.25) & (wmax < 0.01)
    if need_fb.any():
        res[need_fb] = _eval_B7_rankdrop_fb(lo[need_fb], hi[need_fb])
    return res

def _q0_disk_poly_kill_pi(d, Pi, Pi2, Pi3, Pi5, D12p, qsr_all, cand_q0):
    q0_kill = np.zeros(d['N'], dtype=bool)
    if not cand_q0.any():
        return q0_kill
    m = cand_q0
    ns = int(m.sum())
    one = tm_const(1.0, ns)
    zero = tm_const(0.0, ns)
    qsr = qsr_all[m]
    M = _tm_slice(d['M'], m)
    M2 = _tm_slice(d['M2'], m)
    M3 = _tm_slice(d['M3'], m)
    W2 = _tm_slice(d['W2'], m)
    s33W = _tm_slice(d['s33W'], m)
    s32W2 = _tm_slice(d['s32W2'], m)
    x3 = _tm_slice(d['x3'], m)
    x2s32 = _tm_slice(d['x2s32'], m)
    x22s34 = _tm_slice(d['x22s34'], m)
    a23 = _tm_slice(d['a23'], m)
    u3 = _tm_slice(d['u3'], m)
    hX12 = _tm_slice(d['hX12'], m)
    hX13 = _tm_slice(d['hX13'], m)
    hX23 = _tm_slice(d['hX23'], m)
    msum = _tm_slice(d['msum'], m)
    one_p_s32 = _tm_slice(d['one_p_s32'], m)
    x24s38W4M4 = _tm_slice(d['x24s38W4M4'], m)
    Pi_s = _tm_slice(Pi, m)
    Pi2_s = _tm_slice(Pi2, m)
    Pi3_s = _tm_slice(Pi3, m)
    Pi5_s = _tm_slice(Pi5, m)
    D12p_s = _tm_slice(D12p, m)
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    u3x3 = tm_mul(u3, x3)
    rqs_p = [zero, zero, zero, M]
    D13_p = [tm_neg(Pi2_s), zero, one]
    D23_p = [tm_neg(one), zero, one]
    r21_q2 = tm_mul(tm_mul(msum, s32W2), D12p_s)
    r22_p = _p_tm_mul(tm_mul(msum, M2), D13_p)
    r23_q2 = [tm_sub(tm_mul(one_p_s32, Pi_s), u3x3), tm_mul(a23, M3)]
    r23_p = [zero, zero, r23_q2[0], r23_q2[1]]
    r2b_p = [tm_neg(Pi2_s), zero, tm_add(tm_mul(x3, D12p_s), one)]
    m2b_p = _p_sub(_p_tm_mul(hX13, r2b_p), _p_tm_mul(x22s34, r22_p))
    m23_p = _p_sub(_p_tm_mul(hX13, r23_p), _p_tm_mul(tm_mul(x22s34, Pi_s), r22_p))
    c13_p = _p_tm_mul(M2hX13, [tm_neg(Pi5_s), zero, zero, zero, zero, M])
    t33_p = _p_tm_mul(M2, _p_sub(_p_mul(rqs_p, D23_p, zero), [u3]))
    Q12_p = _p_sub(_p_add(_p_sub(_p_mul(_p_tm_mul(M2hX13, _p_add(_p_tm_mul(tm_mul(s33W, Pi3_s), D23_p), _p_tm_mul(tm_mul(u3, Pi_s), D13_p))), r2b_p, zero), _p_mul(_p_tm_mul(tm_mul(M2, Pi3_s), D13_p), m23_p, zero)), _p_mul(_p_tm_mul(tm_mul(x22s34, Pi_s), _p_mul(t33_p, D13_p, zero)), r22_p, zero)), _p_mul(_p_mul(c13_p, D23_p, zero), r23_p, zero))
    MQs_p = [zero, M]
    MQs3_p = [zero, zero, zero, M]
    cTM_q2_p = _p_sub(_p_mul(_p_tm_mul(tm_mul(tm_mul(x22s34, Pi_s), tm_mul(M2, D12p_s)), _p_mul(MQs_p, D13_p, zero)), r22_p, zero), _p_mul(_p_tm_mul(D12p_s, c13_p), r23_q2, zero))
    W2hX12MQsD13 = _p_tm_mul(W2hX12, _p_mul(MQs_p, D13_p, zero))
    pM_q2_p = _p_add(_p_add(_p_neg(_p_mul(W2hX12MQsD13, _p_tm_mul(Pi2_s, m23_p), zero)), [tm_mul(tm_mul(x22s34, tm_mul(M2hX13, s33W)), tm_mul(tm_mul(D12p_s, Pi5_s), r21_q2))]), _p_add(_p_tm_mul(tm_mul(hX12, Pi2_s), cTM_q2_p), _p_tm_mul(u3, _p_sub(_p_add(_p_mul(W2hX12MQsD13, m2b_p, zero), _p_mul(_p_tm_mul(tm_mul(M2hX13, tm_mul(hX12, D12p_s)), MQs3_p), r2b_p, zero)), _p_tm_mul(tm_mul(tm_mul(D12p_s, x22s34), r21_q2), c13_p)))))
    P23_q2_p = _p_add(_p_tm_mul(M2, pM_q2_p), _p_tm_mul(tm_mul(G1, tm_mul(x22s34, Pi2_s)), cTM_q2_p))
    P23_q2_enc = _p_eval_disk(P23_q2_p, qsr)
    Q12_enc = _p_eval_disk(Q12_p, qsr)
    D23_lo = np.maximum(1.0 - qsr ** 2, 0.0)
    k23_q4_lo = tm_lo(Pi_s) ** 2 * tm_lo(hX23) * D23_lo ** 5 * tm_lo(P23_q2_enc) ** 2
    k12_q4_hi = tm_hi(x24s38W4M4) * tm_hi(M2) * qsr ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12p_s) ** 5 * tm_hi(Q12_enc) ** 2
    q0_kill[m] = k23_q4_lo > k12_q4_hi
    return q0_kill

def eval_B7_X7S7_WINF_v3(lo, hi, skip_omega_balls=None):
    N = lo.shape[0]
    sk = np.zeros(N, dtype=bool)
    if skip_omega_balls:
        for cu, cv, pr, pi, rad_u, rad_p in skip_omega_balls:
            du = np.maximum(np.abs(lo[:, 0] - cu), np.abs(hi[:, 0] - cu)) ** 2 + np.maximum(np.abs(lo[:, 1] - cv), np.abs(hi[:, 1] - cv)) ** 2
            dp = np.maximum(np.abs(lo[:, 2] - pr), np.abs(hi[:, 2] - pr)) ** 2 + np.maximum(np.abs(lo[:, 3] - pi), np.abs(hi[:, 3] - pi)) ** 2
            sk |= (du <= (rad_u * 0.99) ** 2) & (dp <= (rad_p * 0.99) ** 2)
        if sk.all():
            return sk
    d = build_u_corner_v3(lo, hi)
    one = d['one']
    zero = tm_const(0.0, N)
    Pic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rPi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    Pi = tm_var(3, Pic, rPi.astype(complex))
    out = sk | d['early_out'] | (tm_lo(Pi) > 1.0001)
    if out.all():
        return out
    Pi2 = tm_mul(Pi, Pi)
    Pi3 = tm_mul(Pi2, Pi)
    Pi5 = tm_mul(Pi3, Pi2)
    M = d['M']
    M2 = d['M2']
    M3 = d['M3']
    W2 = d['W2']
    s33W = d['s33W']
    s32W2 = d['s32W2']
    s36W2 = d['s36W2']
    x3 = d['x3']
    x2s32 = d['x2s32']
    x22s34 = d['x22s34']
    a23 = d['a23']
    u3 = d['u3']
    hX12 = d['hX12']
    hX13 = d['hX13']
    hX23 = d['hX23']
    msum = d['msum']
    one_p_s32 = d['one_p_s32']
    x24s38W4M4 = d['x24s38W4M4']
    D12p = tm_sub(one, Pi2)
    rqs = tm_add(Pi3, s33W)
    nrqs = tm_neg(rqs)
    rqs_hi = tm_hi(rqs)
    M_lo = tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * (1.0 + R_MUL), 1e+30)
    cand_q0 = ~out & d['ok_base'] & (qsr < 0.55)
    q0_kill = _q0_disk_poly_kill_pi(d, Pi, Pi2, Pi3, Pi5, D12p, qsr, cand_q0)
    res = out | q0_kill
    if res.all():
        return res
    Mc = M.c[0]
    rqsc_all = rqs.c[0]
    qsc_all = (rqsc_all / Mc) ** (1.0 / 3.0)
    YQs = np.where(np.abs(qsc_all) > 0.0001, 1.0 / (3.0 * Mc * qsc_all ** 2), 0.0)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc_all, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    u3x3 = tm_mul(u3, x3)
    hX12_3_D12p_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12p, 5))
    K12_fac = tm_mul(tm_mul(rqs, rqs), hX12_3_D12p_5)
    K13_fac = tm_mul(s36W2, tm_pow(hX13, 3))
    W2Pi2 = tm_mul(W2, Pi2)
    r21_q2 = tm_mul(tm_mul(msum, s32W2), D12p)
    x24M2 = tm_mul(x24s38W4M4, M2)
    all_ok = d['ok_base'] & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        Qs3 = tm_mul(Qs2, Qs)
        D13p = tm_sub(Qs2, Pi2)
        D23p = tm_sub(Qs2, one)
        r21_p = tm_mul(r21_q2, Qs2)
        r22p_p = tm_mul(tm_mul(msum, M2), D13p)
        r23_q2 = tm_add(tm_sub(tm_mul(one_p_s32, Pi), u3x3), tm_mul(tm_mul(a23, M3), Qs))
        r23_p = tm_mul(Qs2, r23_q2)
        r2b_p = tm_add(tm_mul(tm_mul(x3, D12p), Qs2), D13p)
        m12_p = tm_sub(tm_mul(hX12, r22p_p), tm_mul(hX13, r21_p))
        m13_p = tm_sub(tm_mul(hX12, r23_p), tm_mul(tm_mul(x22s34, Pi), r21_p))
        m23p_p = tm_sub(tm_mul(hX13, r23_p), tm_mul(tm_mul(x22s34, Pi), r22p_p))
        m1b_p = tm_sub(tm_mul(hX12, r2b_p), tm_mul(x22s34, r21_p))
        m2b_p = tm_sub(tm_mul(hX13, r2b_p), tm_mul(x22s34, r22p_p))
        m3b_p = tm_sub(tm_mul(Pi, r2b_p), r23_p)
        c13_p = tm_mul(tm_sub(tm_mul(rqs, Qs2), Pi5), M2hX13)
        t33_p = tm_mul(M2, tm_sub(tm_mul(rqs, D23p), u3))
        Q12_pi = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, Pi3), D23p), tm_mul(tm_mul(u3, Pi), D13p)), r2b_p)), tm_mul(tm_mul(M2, Pi3), tm_mul(D13p, m23p_p))), tm_mul(tm_mul(x22s34, Pi), tm_mul(tm_mul(t33_p, D13p), r22p_p))), tm_mul(tm_mul(c13_p, D23p), r23_p))
        r31_p = tm_add(tm_neg(tm_mul(tm_mul(W2hX12, rqs), D23p)), tm_mul(tm_mul(x22s34, G1), tm_mul(Pi3, D12p)))
        Q13_pi = tm_sub(tm_add(tm_mul(tm_mul(Pi, tm_mul(t33_p, D12p)), m1b_p), tm_mul(tm_mul(M2, tm_mul(Pi3, D12p)), m13_p)), tm_mul(r31_p, m3b_p))
        MQs = tm_mul(M, Qs)
        MQsD13 = tm_mul(MQs, D13p)
        cTM_q2 = tm_sub(tm_mul(tm_mul(x22s34, Pi), tm_mul(tm_mul(M2, D12p), tm_mul(MQsD13, r22p_p))), tm_mul(tm_mul(c13_p, D12p), r23_q2))
        W2hX12MQsD13 = tm_mul(W2hX12, MQsD13)
        pM_q2 = tm_add(tm_add(tm_neg(tm_mul(W2hX12MQsD13, tm_mul(Pi2, m23p_p))), tm_mul(tm_mul(x22s34, tm_mul(M2hX13, s33W)), tm_mul(tm_mul(D12p, Pi5), r21_q2))), tm_add(tm_mul(hX12, tm_mul(Pi2, cTM_q2)), tm_mul(u3, tm_sub(tm_add(tm_mul(W2hX12MQsD13, m2b_p), tm_mul(tm_mul(tm_mul(M, Qs3), M2hX13), tm_mul(tm_mul(hX12, D12p), r2b_p))), tm_mul(tm_mul(c13_p, D12p), tm_mul(x22s34, r21_q2))))))
        P23_q2 = tm_add(tm_mul(M2, pM_q2), tm_mul(tm_mul(G1, tm_mul(x22s34, Pi2)), cTM_q2))
        Q12_sq = tm_mul(Q12_pi, Q12_pi)
        K12_13 = tm_mul(K12_fac, Q12_sq)
        K13_13 = tm_mul(K13_fac, tm_mul(tm_pow(D13p, 5), tm_mul(Q13_pi, Q13_pi)))
        K12_q4 = tm_mul(tm_mul(x24M2, Qs2), tm_mul(hX12_3_D12p_5, Q12_sq))
        K23_q4 = tm_mul(tm_mul(Pi2, tm_mul(hX23, tm_pow(D23p, 5))), tm_mul(P23_q2, P23_q2))
        k12_lo = tm_lo(rqs) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12p) ** 5 * tm_lo(Q12_pi) ** 2
        k12_hi = tm_hi(rqs) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12p) ** 5 * tm_hi(Q12_pi) ** 2
        k13_lo = tm_lo(s36W2) * tm_lo(hX13) ** 3 * tm_lo(D13p) ** 5 * tm_lo(Q13_pi) ** 2
        k13_hi = tm_hi(s36W2) * tm_hi(hX13) ** 3 * tm_hi(D13p) ** 5 * tm_hi(Q13_pi) ** 2
        k12q4_lo = tm_lo(x24M2) * tm_lo(Qs) ** 2 * tm_lo(hX12) ** 3 * tm_lo(D12p) ** 5 * tm_lo(Q12_pi) ** 2
        k12q4_hi = tm_hi(x24M2) * tm_hi(Qs) ** 2 * tm_hi(hX12) ** 3 * tm_hi(D12p) ** 5 * tm_hi(Q12_pi) ** 2
        k23q4_lo = tm_lo(Pi) ** 2 * tm_lo(hX23) * tm_lo(D23p) ** 5 * tm_lo(P23_q2) ** 2
        k23q4_hi = tm_hi(Pi) ** 2 * tm_hi(hX23) * tm_hi(D23p) ** 5 * tm_hi(P23_q2) ** 2
        k_mod = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (k12q4_lo > k23q4_hi) | (k23q4_lo > k12q4_hi)
        W2hX12rqsD13 = tm_mul(tm_mul(W2hX12, rqs), D13p)
        D12pD13p = tm_mul(D12p, D13p)
        x22Pi3D12D13 = tm_mul(tm_mul(x22s34, Pi3), D12pD13p)
        T_num_pi = tm_sub(tm_sub(tm_mul(tm_add(tm_neg(tm_mul(W2hX12rqsD13, D23p)), tm_mul(G1, x22Pi3D12D13)), m2b_p), tm_mul(tm_mul(c13_p, tm_mul(D12p, D23p)), m1b_p)), tm_mul(tm_mul(M2, x22Pi3D12D13), m12_p))
        A_m1 = tm_mul(hX12_3_D12p_5, Q12_sq)
        B_m1 = tm_mul(W2Pi2, tm_mul(T_num_pi, T_num_pi))
        k_b = k_mod | tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_q4, K23_q4)) | m1_reality_kill(A_m1, B_m1)
        all_ok = all_ok & k_b
    res = res | all_ok
    wmax = np.max(hi - lo, axis=1)
    need_fb = ~res & (tm_lo(Pi) > 0.25) & (wmax < 0.008)
    if need_fb.any():
        res[need_fb] = eval_B4_X7S7(lo[need_fb], hi[need_fb], skip_omega_balls=skip_omega_balls, invert_P=True)
    return res

def eval_B9_WINF_ZETA_v3(lo, hi, s3_ball=None):
    res = eval_B9_WINF_ZETA(lo, hi, s3_ball=s3_ball)
    if res.all():
        return res
    m = ~res
    lo_s, hi_s = (lo[m], hi[m])
    N = lo_s.shape[0]
    x2c = (lo_s[:, 0] + hi_s[:, 0]) / 2
    rx2 = (hi_s[:, 0] - lo_s[:, 0]) / 2
    s3c = (lo_s[:, 1] + hi_s[:, 1]) / 2
    rs3 = (hi_s[:, 1] - lo_s[:, 1]) / 2
    zc = (lo_s[:, 2] + hi_s[:, 2]) / 2 + 1j * (lo_s[:, 3] + hi_s[:, 3]) / 2
    rz = 0.5 * np.hypot(hi_s[:, 2] - lo_s[:, 2], hi_s[:, 3] - lo_s[:, 3]) * (1.0 + R_MUL) + R_TINY
    x2 = tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = tm_var(2, s3c.astype(complex), rs3.astype(complex))
    ze = tm_var(3, zc, rz.astype(complex))
    one = tm_const(1.0, N)
    zero = tm_const(0.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = solve_W_tm2(x2, s3, x2c, s3c)
    Xi = tm_mul(a23, ze)
    s33W = tm_mul(s3_3, W)
    M = tm_add(one, s33W)
    W2 = tm_mul(W, W)
    M2 = tm_mul(M, M)
    W3 = tm_mul(W2, W)
    M3 = tm_mul(M2, M)
    x2s32 = tm_mul(x2, s3_2)
    x22s34 = tm_mul(x2_2, s3_4)
    x22s36 = tm_mul(x2_2, s3_6)
    hX12 = tm_sub(tm_mul(x22s36, W2), one)
    hX13 = tm_sub(tm_mul(x22s34, M2), one)
    one_p_s32 = tm_add(one, s3_2)
    msum = tm_add(x2s32, one_p_s32)
    Xi2 = tm_mul(Xi, Xi)
    Xi3 = tm_mul(Xi2, Xi)
    Xi5 = tm_mul(Xi3, Xi2)
    D12i = tm_sub(one, tm_mul(s3_2, Xi2))
    rqs = tm_add(Xi3, W)
    nrqs = tm_neg(rqs)
    Mc = M.c[0]
    rqsc = rqs.c[0]
    qsc = (rqsc / Mc) ** (1.0 / 3.0)
    YQs = np.where(np.abs(qsc) > 0.0001, 1.0 / (3.0 * Mc * qsc ** 2), 0.0)
    Qs0, okQ = tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, tm_mul_unit(OM1, Qs0), tm_mul_unit(OM2, Qs0)]
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    msW2D12i = tm_mul(tm_mul(msum, W2), D12i)
    msM2 = tm_mul(msum, M2)
    s32D12i = tm_mul(s3_2, D12i)
    W2hX12rqs = tm_mul(W2hX12, rqs)
    hX12_3_D12i_5 = tm_mul(tm_pow(hX12, 3), tm_pow(D12i, 5))
    K12_13_fac = tm_mul(tm_mul(rqs, rqs), hX12_3_D12i_5)
    K13_13_fac = tm_mul(tm_mul(s3_6, W2), tm_pow(hX13, 3))
    W2ze2 = tm_mul(W2, tm_mul(ze, ze))
    Xi_d = tm_mul(x2s32, ze)
    a23_d = x2s32
    all_ok = okW & okQ
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = tm_mul(Qs, Qs)
        D13i = tm_sub(Qs2, Xi2)
        D23i = tm_sub(tm_mul(s3_2, Qs2), one)
        r21_i = tm_mul(msW2D12i, Qs2)
        r22p_i = tm_mul(msM2, D13i)
        r23p_z = tm_mul(Qs2, tm_add(tm_mul(one_p_s32, ze), tm_sub(tm_mul(M3, Qs), tm_mul(s3_4, W3))))
        r2b_i = tm_add(tm_mul(s32D12i, Qs2), D13i)
        m13_z = tm_sub(tm_mul(hX12, r23p_z), tm_mul(tm_mul(x22s36, ze), r21_i))
        m1b_i = tm_sub(tm_mul(hX12, r2b_i), tm_mul(x22s36, r21_i))
        m2b_i = tm_sub(tm_mul(hX13, r2b_i), tm_mul(x22s34, r22p_i))
        m3b_z = tm_sub(tm_mul(ze, r2b_i), r23p_z)
        m12_i = tm_sub(tm_mul(hX12, r22p_i), tm_mul(tm_mul(s3_2, hX13), r21_i))
        c13_i = tm_mul(tm_sub(tm_mul(rqs, Qs2), Xi5), M2hX13)
        r32_i = tm_mul(c13_i, D23i)
        t33_i = tm_mul(M2, tm_sub(tm_mul(rqs, D23i), tm_mul(a23, W3)))
        q33_i = tm_mul(t33_i, D13i)
        r32_eff = tm_add(r32_i, tm_mul(tm_mul(M2, Xi3), tm_mul(D13i, hX13)))
        Q12_0z = tm_add(tm_add(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(W, tm_mul(Xi, Xi_d)), D23i), tm_mul(tm_mul(W3, a23_d), D13i)), r2b_i)), tm_mul(tm_mul(M2, tm_mul(Xi2, a23_d)), tm_mul(D13i, tm_mul(tm_mul(x22s34, ze), r22p_i)))), tm_mul(q33_i, r22p_i))
        Q12_z = tm_sub(tm_mul(tm_mul(x22s34, ze), Q12_0z), tm_mul(r32_eff, r23p_z))
        r31_i = tm_add(tm_neg(tm_mul(W2hX12rqs, D23i)), tm_mul(tm_mul(x22s34, G1), tm_mul(Xi3, D12i)))
        Q13_z = tm_sub(tm_add(tm_mul(tm_mul(ze, tm_mul(t33_i, D12i)), m1b_i), tm_mul(tm_mul(M2, tm_mul(Xi3, D12i)), m13_z)), tm_mul(r31_i, m3b_z))
        D12iD13i = tm_mul(D12i, D13i)
        x22Xi3D12D13 = tm_mul(tm_mul(x22s34, Xi3), D12iD13i)
        T_num_i = tm_sub(tm_sub(tm_mul(tm_add(tm_neg(tm_mul(W2hX12rqs, tm_mul(D13i, D23i))), tm_mul(G1, x22Xi3D12D13)), m2b_i), tm_mul(tm_mul(c13_i, tm_mul(D12i, D23i)), m1b_i)), tm_mul(tm_mul(M2, x22Xi3D12D13), m12_i))
        A_m1 = tm_mul(hX12_3_D12i_5, tm_mul(Q12_z, Q12_z))
        B_m1 = tm_mul(W2ze2, tm_mul(T_num_i, T_num_i))
        K12_13_z = tm_mul(K12_13_fac, tm_mul(Q12_z, Q12_z))
        K13_13_z = tm_mul(K13_13_fac, tm_mul(tm_pow(D13i, 5), tm_mul(Q13_z, Q13_z)))
        all_ok = all_ok & (m1_reality_kill(A_m1, B_m1) | tm_nz(tm_sub(K12_13_z, K13_13_z)))
    res[m] = all_ok
    return res

def eval_B4_P1_X7S7_v3(lo, hi, skip_u_rad=1.0 / 64.0):
    d = build_u_corner_v3(lo, hi)
    N = d['N']
    one = d['one']
    epc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rep = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + R_MUL) + R_TINY
    ep = tm_var(3, epc, rep.astype(complex))
    du_hi2 = np.maximum(np.abs(lo[:, 0] - UR0), np.abs(hi[:, 0] - UR0)) ** 2 + np.maximum(np.abs(lo[:, 1] - UI0), np.abs(hi[:, 1] - UI0)) ** 2
    out = d['early_out'] | (tm_lo(ep) > 1.0 / 16.0 + 0.0001) | (du_hi2 <= (skip_u_rad * 0.99) ** 2)
    if out.all():
        return out
    M = d['M']
    M2 = d['M2']
    M3 = d['M3']
    W2 = d['W2']
    s33W = d['s33W']
    s32W2 = d['s32W2']
    s36W2 = d['s36W2']
    x3 = d['x3']
    x2s32 = d['x2s32']
    x22s34 = d['x22s34']
    a23 = d['a23']
    u3 = d['u3']
    hX12 = d['hX12']
    hX13 = d['hX13']
    hX23 = d['hX23']
    msum = d['msum']
    one_p_s32 = d['one_p_s32']
    x24s38W4M4 = d['x24s38W4M4']
    M2hX13 = tm_mul(M2, hX13)
    W2hX12 = tm_mul(W2, hX12)
    G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
    P = tm_add(one, ep)
    P2 = tm_mul(P, P)
    P3 = tm_mul(P2, P)
    ep2 = tm_mul(ep, ep)
    D12_e = tm_add(tm_const(2.0, N), ep)
    D12 = tm_mul(ep, D12_e)
    P3m1_e = tm_add(tm_const(3.0, N), tm_add(tm_sc(ep, 3.0), ep2))
    rq = tm_add(M, tm_mul(tm_mul(s33W, ep), P3m1_e))
    s33Wc = s33W.c[0]
    Mc = M.c[0]
    p3m1c = 3.0 + 3.0 * epc + epc ** 2
    dQ0 = s33Wc * p3m1c / (3.0 * Mc)
    for _ in range(10):
        f = Mc * (3 * dQ0 + 3 * epc * dQ0 ** 2 + epc ** 2 * dQ0 ** 3) - s33Wc * p3m1c
        fp = Mc * (3 + 6 * epc * dQ0 + 3 * epc ** 2 * dQ0 ** 2)
        dQ0 -= f / np.where(np.abs(fp) > 1e-12, fp, 1.0)
    YdQ = 1.0 / (Mc * (3 + 6 * epc * dQ0 + 3 * epc ** 2 * dQ0 ** 2))
    dQ, okQ = tm_root_quad([tm_neg(tm_mul(s33W, P3m1_e)), tm_sc(M, 3.0), tm_sc(tm_mul(M, ep), 3.0), tm_mul(M, ep2)], dQ0, YdQ)
    Q0 = tm_add(one, tm_mul(ep, dQ))
    p3_p = tm_mul(u3, P)
    p3 = tm_mul(p3_p, P2)
    u3x3_P = tm_mul(tm_mul(u3, x3), P)
    R21_c = tm_mul(tm_mul(msum, s32W2), D12)
    R21_ce = tm_mul(tm_mul(msum, s32W2), D12_e)
    msM2 = tm_mul(msum, M2)
    R23_0 = tm_sub(one_p_s32, u3x3_P)
    R23_q = tm_mul(a23, M3)
    C12_p_c = tm_neg(tm_mul(W2hX12, rq))
    C12_c = tm_mul(C12_p_c, P2)
    M2rq = tm_mul(M2, rq)
    P2M2 = tm_mul(P2, M2)
    P2M2p3 = tm_mul(P2M2, p3)
    diff13T_pe = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12_e))
    all_ok = d['ok_base'] & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = tm_mul(Q, Q)
            D13_e = tm_mul(dQ, tm_add(Q, one))
            D13 = tm_mul(ep, D13_e)
            D23_e = tm_mul(tm_sub(dQ, one), tm_add(Q, P))
            D23 = tm_mul(ep, D23_e)
            r21_e = tm_mul(R21_ce, Q2)
            r22p_e = tm_mul(msM2, D13_e)
            r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
            r2b_e = tm_add(tm_mul(tm_mul(x3, D12_e), Q2), tm_mul(P2, D13_e))
            m13_e = tm_sub(tm_mul(hX12, tm_mul(P2, r2_3p)), tm_mul(tm_mul(x22s34, ep), r21_e))
            m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(tm_mul(x22s34, ep), r22p_e))
            m1b_e = tm_sub(tm_mul(hX12, r2b_e), tm_mul(x22s34, r21_e))
            m2b_e = tm_sub(tm_mul(hX13, r2b_e), tm_mul(tm_mul(x22s34, P2), r22p_e))
            m3b_red = tm_sub(tm_mul(ep, r2b_e), tm_mul(P2, r2_3p))
            sWD = tm_mul(s33W, D12_e)
            bracket_e2 = tm_add(tm_mul(D13_e, P3m1_e), tm_add(tm_mul(P3m1_e, tm_mul(ep, sWD)), sWD))
            c13_e = tm_mul(tm_add(tm_mul(M, D13_e), tm_mul(tm_mul(s33W, P3m1_e), Q2)), M2hX13)
            t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
            Q12_e2 = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23_e), tm_mul(p3, D13_e)), r2b_e)), tm_mul(P2M2, tm_mul(D13_e, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13_e), r22p_e))), tm_mul(tm_mul(c13_e, D23_e), r2_3p))
            r31_e = tm_add(tm_mul(C12_c, D23_e), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12_e)))
            Q13_e = tm_sub(tm_mul(tm_mul(t33, D12_e), tm_mul(ep, m1b_e)), tm_sub(tm_mul(r31_e, m3b_red), tm_mul(tm_mul(P2M2, D12_e), m13_e)))
            c12_e = tm_mul(C12_p_c, D13_e)
            c13_0e2 = tm_mul(c13_e, D12_e)
            cT22_e2 = tm_sub(tm_mul(tm_mul(x22s34, M2rq), tm_mul(tm_mul(D12_e, D13_e), tm_mul(ep, r22p_e))), tm_mul(c13_0e2, r2_3p))
            partM_e2 = tm_sub(tm_add(tm_mul(tm_mul(c12_e, P2), m23p), tm_add(tm_mul(diff13T_pe, r21_e), tm_mul(hX12, cT22_e2))), tm_mul(p3_p, tm_sub(tm_mul(tm_mul(c12_e, P2), m2b_e), tm_mul(tm_mul(c13_0e2, ep), m1b_e))))
            partG_e2 = tm_add(tm_mul(diff13T_pe, r2b_e), tm_mul(x22s34, cT22_e2))
            P23_e2 = tm_add(tm_mul(M2, partM_e2), tm_mul(G1, partG_e2))
            K12_b0 = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12_e, 5), tm_mul(Q12_e2, Q12_e2)))
            K13_b0 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13_e, 5), tm_mul(Q13_e, Q13_e)))
            K12_23 = tm_mul(x24s38W4M4, K12_b0)
            K23_b0 = tm_mul(tm_mul(hX23, tm_pow(D23_e, 5)), tm_mul(P23_e2, P23_e2))
            killed = tm_nz(tm_sub(K12_b0, K13_b0)) | tm_nz(tm_sub(K12_23, K23_b0))
        else:
            Q = tm_mul_unit(OM1 if b == 1 else OM2, Q0)
            Q2 = tm_mul(Q, Q)
            D13 = tm_sub(Q2, one)
            D23 = tm_sub(Q2, P2)
            r2_1 = tm_mul(R21_c, Q2)
            r2_2p = tm_mul(msM2, D13)
            r2_2 = tm_mul(P2, r2_2p)
            r2_3p = tm_mul(Q2, tm_add(R23_0, tm_mul(R23_q, Q)))
            r2_3 = tm_mul(P2, r2_3p)
            r2_b = tm_add(tm_mul(tm_mul(x3, D12), Q2), tm_mul(P2, D13))
            m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
            m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
            m23 = tm_mul(P2, m23p)
            m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
            m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
            m3b_red = tm_sub(r2_b, r2_3)
            c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
            r32_d12 = tm_mul(c13_d12, D23)
            t33 = tm_sub(tm_mul(M2rq, D23), P2M2p3)
            Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(P2M2, tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
            r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
            Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(P2M2, D12)), m13)))
            c12_p = tm_mul(C12_p_c, D13)
            c12_0 = tm_mul(c12_p, P2)
            c13_0 = tm_mul(c13_d12, D12)
            cT22 = tm_sub(tm_mul(tm_mul(x22s34, M2rq), tm_mul(tm_mul(D12, D13), r2_2p)), tm_mul(c13_0, r2_3p))
            diff13T_p = tm_mul(ep, diff13T_pe)
            partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
            partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
            P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
            K12_13 = tm_mul(tm_mul(tm_mul(rq, rq), tm_pow(hX12, 3)), tm_mul(tm_pow(D12, 5), tm_mul(Q12_p, Q12_p)))
            K13_13 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
            K12_23 = tm_mul(x24s38W4M4, K12_13)
            K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
            killed = tm_nz(tm_sub(K12_13, K13_13)) | tm_nz(tm_sub(K12_23, K23_23)) | tm_nz(tm_sub(tm_mul(x24s38W4M4, K13_13), K23_23))
        all_ok = all_ok & killed
    return out | all_ok

def verify_b4_s3_1_conjsym_ball():
    ur0 = -0.44195103259419755
    ui0 = 0.5538104329656771
    Pr0 = -0.25206518037022885
    Pi0 = -0.8235254298988243

    def chk(exp):
        rad = 1.0 / 2 ** exp
        ur = tm_var(1, np.array([ur0 + 0j]), np.array([rad + 0j]))
        ui = tm_var(2, np.array([ui0 + 0j]), np.array([rad + 0j]))
        P = tm_var(3, np.array([Pr0 + 1j * Pi0]), np.array([rad + 0j]))
        one = tm_const(1.0, 1)
        zero = tm_const(0.0, 1)
        u = tm_add(ur, tm_mul(tm_const(1j, 1), ui))
        R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
        R2 = tm_mul(R, R)
        num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
        den_x2 = tm_sub(R2, ur)
        inv_den, ok1 = tm_inv_quad(den_x2)
        x2 = tm_mul(num_x2, inv_den)
        inv_num, ok2 = tm_inv_quad(num_x2)
        mu2 = tm_mul(den_x2, inv_num)
        u2 = tm_mul(u, u)
        inv_u2, ok3 = tm_inv_quad(u2)
        one_p = tm_add(one, tm_mul(mu2, u))
        mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
        mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
        mu3, ok4 = tm_cbrt_quad(mu3_3_r)
        inv_mu3, ok5 = tm_inv_quad(mu3)
        x3 = tm_mul(mu2, inv_mu3)
        s33W = tm_mul(u, mu2)
        M = tm_add(one, s33W)
        M2 = tm_mul(M, M)
        M3 = tm_mul(M2, M)
        M4 = tm_mul(M2, M2)
        u3 = tm_mul(u2, u)
        u4 = tm_mul(u2, u2)
        mu2_2 = tm_mul(mu2, mu2)
        mu3_2 = tm_mul(mu3, mu3)
        s32W2 = tm_mul(u2, mu3_2)
        s36W2 = tm_mul(u2, mu2_2)
        W2 = tm_mul(u2, tm_mul(mu3_3_r, x2))
        inv_mu3_2 = tm_mul(inv_mu3, inv_mu3)
        a23 = tm_mul(inv_mu3_2, inv_mu3)
        x2s32 = inv_mu3
        x22s34 = inv_mu3_2
        hX12 = tm_sub(u2, one)
        hX13 = tm_sub(tm_mul(inv_mu3_2, M2), one)
        hX23 = tm_sub(M2, s32W2)
        one_p_s32 = tm_add(one, x3)
        msum = tm_add(x2s32, one_p_s32)
        x24s38W4M4 = tm_mul(tm_mul(u4, tm_mul(mu3_2, tm_mul(x2, x2))), M4)
        P2 = tm_mul(P, P)
        P3 = tm_mul(P2, P)
        D12 = tm_sub(P2, one)
        rq = tm_add(one, tm_mul(s33W, P3))
        nrq = tm_neg(rq)
        p3_p = tm_mul(u3, P)
        p3 = tm_mul(p3_p, P2)
        u3x3_P = tm_mul(tm_mul(u3, x3), P)
        G1 = tm_mul(tm_mul(x2s32, M2), tm_mul(W2, hX12))
        Mc = M.c[0]
        rqc = rq.c[0]
        q_c = np.array([Pr0 - 1j * Pi0], dtype=np.complex128)
        for _ in range(10):
            q_c -= (Mc * q_c ** 3 - rqc) / (3 * Mc * q_c ** 2)
        Q, okQ = tm_root_quad([nrq, zero, zero, M], q_c, 1.0 / (3.0 * Mc * q_c ** 2))
        Q2 = tm_mul(Q, Q)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(tm_mul(tm_mul(msum, s32W2), D12), Q2)
        r2_2p = tm_mul(tm_mul(msum, M2), D13)
        r2_2 = tm_mul(P2, r2_2p)
        r2_3p = tm_mul(Q2, tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q)))
        r2_3 = tm_mul(P2, r2_3p)
        r2_b = tm_add(tm_mul(tm_mul(x3, D12), Q2), tm_mul(P2, D13))
        m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
        m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
        m23 = tm_mul(P2, m23p)
        m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
        m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
        m3b_red = tm_sub(r2_b, r2_3)
        M2hX13 = tm_mul(M2, hX13)
        W2hX12 = tm_mul(W2, hX12)
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        r32_d12 = tm_mul(c13_d12, D23)
        t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
        Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(tm_mul(P2, M2), tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
        C12_p_c = tm_neg(tm_mul(W2hX12, rq))
        C12_c = tm_mul(C12_p_c, P2)
        r31_d13 = tm_add(tm_mul(C12_c, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
        Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b_red), tm_mul(tm_neg(tm_mul(tm_mul(P2, M2), D12)), m13)))
        c12_p = tm_mul(C12_p_c, D13)
        c12_0 = tm_mul(c12_p, P2)
        c13_0 = tm_mul(c13_d12, D12)
        cT22 = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12, D13), r2_2p)), tm_mul(c13_0, r2_3p))
        diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
        partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
        partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
        P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
        K12_13 = tm_mul(tm_mul(tm_mul(rq, rq), tm_mul(tm_pow(hX12, 3), tm_pow(D12, 5))), tm_mul(Q12_p, Q12_p))
        K13_13 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
        K12_23 = tm_mul(x24s38W4M4, K12_13)
        K23_23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
        F1 = tm_sub(K12_13, K13_13)
        F2 = tm_sub(K12_23, K23_23)

        def row_mat(F):
            c1, c2, c3 = (F.c[1, 0], F.c[2, 0], F.c[3, 0])
            return np.array([[c1.real, c2.real, c3.real, -c3.imag], [c1.imag, c2.imag, c3.imag, c3.real]])
        L = np.vstack([row_mat(F1), row_mat(F2)])
        Y = np.linalg.inv(L)
        q1 = float(np.sum(lean_cAbsHi(F1.c[4:, 0])) + F1.rem[0])
        q2 = float(np.sum(lean_cAbsHi(F2.c[4:, 0])) + F2.rem[0])
        err = 2.0 * (np.abs(Y[:, 0]) + np.abs(Y[:, 1])) * q1 + 2.0 * (np.abs(Y[:, 2]) + np.abs(Y[:, 3])) * q2
        m = float(np.max(err))
        return (bool((ok1 & ok2 & ok3 & ok4 & ok5 & okQ)[0]) and m < 0.5, rad, round(m, 4))
    for exp in range(11, 20):
        ok_all, rad, m = chk(exp)
        if ok_all:
            return dict(ok=True, ur=ur0, ui=ui0, Pr=Pr0, Pi=Pi0, rad=rad, margin=m, reason='ConjSym (s3=1, a2=a3, D0_3=conj(D0_2), Q=conj(P), m1^2=+2.6268) contradicts hNotIso')
    ok_all, rad, m = chk(19)
    return dict(ok=ok_all, ur=ur0, ui=ui0, Pr=Pr0, Pi=Pi0, rad=rad, margin=m)

def verify_local_omega_balls_v3():
    skip_in, skip_out, info = verify_local_omega_balls()
    z3_ok = info['z3_ok']
    r_w3 = min(z3_ok['(w3,w3,b0)'][1], z3_ok['(w3,w3,b1)'][1], z3_ok['(w3,w3,b2)'][1])
    r_w32 = min(z3_ok['(w3,w3^2,b0)'][1], z3_ok['(w3,w3^2,b1)'][1], z3_ok['(w3,w3^2,b2)'][1])
    skip_out = list(skip_out)
    skip_out.append((UR0, UI0, OM2.real, OM2.imag, r_w3, r_w3 / (1.0 + 2.0 * r_w3)))
    skip_out.append((UR0, UI0, OM1.real, OM1.imag, r_w32, r_w32 / (1.0 + 2.0 * r_w32)))

    def eval_omega_branch_tm2_v3(r_u, P0, r_p, Qtgt):
        ur = tm_var(1, np.array([UR0 + 0j]), np.array([r_u + 0j]))
        ui = tm_var(2, np.array([UI0 + 0j]), np.array([r_u + 0j]))
        P = tm_var(3, np.array([P0]), np.array([r_p + 0j]))
        one = tm_const(1.0, 1)
        zero = tm_const(0.0, 1)
        u = tm_add(ur, tm_mul(tm_const(1j, 1), ui))
        R = tm_add(tm_mul(ur, ur), tm_mul(ui, ui))
        R2 = tm_mul(R, R)
        num_x2 = tm_mul(R, tm_sub(one, tm_mul(R, ur)))
        den_x2 = tm_sub(R2, ur)
        inv_den, ok1 = tm_inv_quad(den_x2)
        x2 = tm_mul(num_x2, inv_den)
        inv_num, ok2 = tm_inv_quad(num_x2)
        mu2 = tm_mul(den_x2, inv_num)
        u2 = tm_mul(u, u)
        inv_u2, ok3 = tm_inv_quad(u2)
        one_p = tm_add(one, tm_mul(mu2, u))
        mu3_3 = tm_neg(tm_mul(tm_mul(tm_add(u2, mu2), tm_mul(one_p, one_p)), inv_u2))
        mu3_3_r = TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
        mu3, ok4 = tm_cbrt_quad(mu3_3_r)
        inv_mu3, ok5 = tm_inv_quad(mu3)
        x3 = tm_mul(mu2, inv_mu3)
        s33W = tm_mul(u, mu2)
        M = tm_add(one, s33W)
        M2 = tm_mul(M, M)
        M3 = tm_mul(M2, M)
        M4 = tm_mul(M2, M2)
        u3 = tm_mul(u2, u)
        u4 = tm_mul(u2, u2)
        s32W2 = tm_mul(u2, tm_mul(mu3, mu3))
        s36W2 = tm_mul(u2, tm_mul(mu2, mu2))
        W2 = tm_mul(u2, tm_mul(mu3_3_r, x2))
        inv_mu3_2 = tm_mul(inv_mu3, inv_mu3)
        a23 = tm_mul(inv_mu3_2, inv_mu3)
        x2s32 = inv_mu3
        x22s34 = inv_mu3_2
        hX12 = tm_sub(u2, one)
        hX13 = tm_sub(tm_mul(inv_mu3_2, M2), one)
        hX23 = tm_sub(M2, s32W2)
        one_p_s32 = tm_add(one, x3)
        msum = tm_add(x2s32, one_p_s32)
        x24s38W4M4 = tm_mul(tm_mul(u4, tm_mul(tm_mul(mu3, mu3), tm_mul(x2, x2))), M4)
        P2 = tm_mul(P, P)
        P3 = tm_mul(P2, P)
        D12 = tm_sub(P2, one)
        rq = tm_add(one, tm_mul(s33W, P3))
        nrq = tm_neg(rq)
        p3_p = tm_mul(u3, P)
        p3 = tm_mul(p3_p, P2)
        u3x3_P = tm_mul(tm_mul(u3, x3), P)
        Mc = M.c[0]
        rqc = rq.c[0]
        q_c = np.array([Qtgt], dtype=np.complex128)
        for _ in range(12):
            q_c -= (Mc * q_c ** 3 - rqc) / (3 * Mc * q_c ** 2)
        Q, okQ = tm_root_quad([nrq, zero, zero, M], q_c, 1.0 / (3.0 * Mc * q_c ** 2))
        Q2 = tm_mul(Q, Q)
        D13 = tm_sub(Q2, one)
        D23 = tm_sub(Q2, P2)
        r2_1 = tm_mul(tm_mul(tm_mul(msum, s32W2), D12), Q2)
        r2_2p = tm_mul(tm_mul(msum, M2), D13)
        r2_2 = tm_mul(P2, r2_2p)
        r2_3p = tm_mul(Q2, tm_add(tm_sub(one_p_s32, u3x3_P), tm_mul(tm_mul(a23, M3), Q)))
        r2_3 = tm_mul(P2, r2_3p)
        r2_b = tm_add(tm_mul(tm_mul(x3, D12), Q2), tm_mul(P2, D13))
        m13 = tm_sub(tm_mul(hX12, r2_3), tm_mul(x22s34, r2_1))
        m23p = tm_sub(tm_mul(hX13, r2_3p), tm_mul(x22s34, r2_2p))
        m23 = tm_mul(P2, m23p)
        m1b = tm_sub(tm_mul(hX12, r2_b), tm_mul(x22s34, r2_1))
        m2b = tm_sub(tm_mul(hX13, r2_b), tm_mul(x22s34, r2_2))
        m3b = tm_sub(r2_b, r2_3)
        M2hX13 = tm_mul(M2, hX13)
        W2hX12 = tm_mul(W2, hX12)
        G1 = tm_mul(tm_mul(x2s32, M2), W2hX12)
        c13_d12 = tm_mul(tm_sub(tm_mul(rq, Q2), one), M2hX13)
        r32_d12 = tm_mul(c13_d12, D23)
        t33 = tm_sub(tm_mul(tm_mul(M2, rq), D23), tm_mul(tm_mul(P2, M2), p3))
        Q12_p = tm_sub(tm_add(tm_sub(tm_mul(M2hX13, tm_mul(tm_add(tm_mul(tm_mul(s33W, P), D23), tm_mul(p3, D13)), r2_b)), tm_mul(tm_mul(P2, M2), tm_mul(D13, m23p))), tm_mul(x22s34, tm_mul(tm_mul(t33, D13), r2_2p))), tm_mul(r32_d12, r2_3p))
        C12_p = tm_neg(tm_mul(W2hX12, rq))
        C12 = tm_mul(C12_p, P2)
        r31_d13 = tm_add(tm_mul(C12, D23), tm_mul(tm_mul(x22s34, G1), tm_mul(P2, D12)))
        Q13 = tm_sub(tm_mul(tm_mul(t33, D12), m1b), tm_add(tm_mul(r31_d13, m3b), tm_mul(tm_neg(tm_mul(tm_mul(P2, M2), D12)), m13)))
        c12_p = tm_mul(C12_p, D13)
        c12_0 = tm_mul(c12_p, P2)
        c13_0 = tm_mul(c13_d12, D12)
        cT22 = tm_sub(tm_mul(tm_mul(x22s34, tm_mul(M2, rq)), tm_mul(tm_mul(D12, D13), r2_2p)), tm_mul(c13_0, r2_3p))
        diff13T_p = tm_mul(tm_mul(tm_mul(x22s34, M2hX13), s33W), tm_mul(P, D12))
        partM = tm_sub(tm_add(tm_add(tm_mul(c12_p, m23), tm_mul(diff13T_p, r2_1)), tm_mul(hX12, cT22)), tm_mul(p3_p, tm_sub(tm_mul(c12_0, m2b), tm_mul(c13_0, m1b))))
        partG = tm_add(tm_mul(diff13T_p, r2_b), tm_mul(x22s34, cT22))
        P23_p = tm_add(tm_mul(M2, partM), tm_mul(G1, partG))
        K12 = tm_mul(tm_mul(tm_mul(rq, rq), tm_mul(tm_pow(hX12, 3), tm_pow(D12, 5))), tm_mul(Q12_p, Q12_p))
        K13 = tm_mul(tm_mul(tm_mul(s36W2, tm_pow(hX13, 3)), P2), tm_mul(tm_pow(D13, 5), tm_mul(Q13, Q13)))
        K23 = tm_mul(tm_mul(hX23, tm_pow(D23, 5)), tm_mul(P23_p, P23_p))
        return dict(ok=bool((ok1 & ok2 & ok3 & ok4 & ok5 & okQ)[0]), f1=tm_sub(K12, K13), f2=tm_sub(tm_mul(x24s38W4M4, K12), K23))

    def check_jac(F1, F2):

        def rm(F):
            c1, c2, c3 = (F.c[1, 0], F.c[2, 0], F.c[3, 0])
            return np.array([[c1.real, c2.real, c3.real, -c3.imag], [c1.imag, c2.imag, c3.imag, c3.real]])
        L = np.vstack([rm(F1), rm(F2)])
        Y = np.linalg.inv(L)
        q1 = float(np.sum(lean_cAbsHi(F1.c[4:, 0])) + F1.rem[0])
        q2 = float(np.sum(lean_cAbsHi(F2.c[4:, 0])) + F2.rem[0])
        m = float(np.max(2.0 * (np.abs(Y[:, 0]) + np.abs(Y[:, 1])) * q1 + 2.0 * (np.abs(Y[:, 2]) + np.abs(Y[:, 3])) * q2))
        return (m < 0.8, m)
    extra_r9 = []
    for P_rt, Q_rt in [(-0.02387923856470002 - 0.9997148506064804j, 0.5346057042254471 - 0.5475278687061547j), (0.9129349661708384 + 0.9350020265529073j, 0.9129349661708384 - 0.9350020265529073j)]:
        for exp in range(10, 18):
            r = 1.0 / 2 ** exp
            dr = eval_omega_branch_tm2_v3(r, P_rt, r, Q_rt)
            if not dr['ok']:
                continue
            ok_k, m_k = check_jac(dr['f1'], dr['f2'])
            if not ok_k:
                continue
            other_ok = True
            for k in (1, 2):
                dr2 = eval_omega_branch_tm2_v3(r, P_rt, r, Q_rt * OM1 ** k)
                if not (dr2['ok'] and bool((tm_nz(dr2['f1']) | tm_nz(dr2['f2']))[0])):
                    other_ok = False
                    break
            if other_ok:
                Pi_rt = 1.0 / P_rt
                aP = abs(P_rt)
                r_Pi = r / (aP * aP + 2.0 * aP * r)
                skip_out.append((UR0, UI0, Pi_rt.real, Pi_rt.imag, r, r_Pi))
                extra_r9.append(dict(P=f'{P_rt.real:+.5f}{P_rt.imag:+.5f}j', Pi=f'{Pi_rt.real:+.5f}{Pi_rt.imag:+.5f}j', ok=True, r_u=r, r_Pi=round(r_Pi, 7), margin=round(m_k, 4)))
                break
    info['r9_extra_skip_out'] = extra_r9
    b4_s3_ball = verify_b4_s3_1_conjsym_ball()
    info['b4_s3_1_conjsym_ball'] = b4_s3_ball
    skip_in = list(skip_in)
    if b4_s3_ball.get('ok'):
        skip_in.append((b4_s3_ball['ur'], b4_s3_ball['ui'], b4_s3_ball['Pr'], b4_s3_ball['Pi'], b4_s3_ball['rad'], b4_s3_ball['rad']))
    return (skip_in, skip_out, info)

def run_tile_v3(task):
    tid, batch, init_lo, init_hi, weights, max_depth, max_live, skip_mode, skip_balls, emit_dir = task
    t0 = time.time()
    lo = np.array(init_lo, dtype=np.float64)
    hi = np.array(init_hi, dtype=np.float64)
    wts = np.array(weights, dtype=np.float64)
    acc = 0
    emitted = []
    fn_map = {'B1_R1': eval_B1_R1, 'B2_MAIN': eval_B2_MAIN, 'B3_P1': eval_B3_P1, 'B4_X7S7': lambda a, b: eval_B4_X7S7(a, b, skip_omega_balls=skip_balls, invert_P=False), 'B4_P1_X7S7': eval_B4_P1_X7S7_v3, 'B6_WMID_SM': eval_B6_WMID_smallPi, 'B6_WMID_OUT': eval_B6_WMID_outer_v3, 'B7_WINF_BULK': eval_B7_WINF_BULK_v3, 'B7_X7S7_WINF': lambda a, b: eval_B7_X7S7_WINF_v3(a, b, skip_omega_balls=skip_balls), 'B8_WINF_ANN': eval_B8_WINF_ANN, 'B9_WINF_ZETA': lambda a, b: eval_B9_WINF_ZETA_v3(a, b, s3_ball=skip_balls)}
    eval_fn = fn_map[batch]
    for d in range(max_depth):
        if len(lo) == 0:
            break
        if skip_mode == 'unit_P_no_p1':
            keep = ~skip_disk_p1(lo, hi) & ~skip_out_unit_P(lo, hi)
            lo = lo[keep]
            hi = hi[keep]
            if len(lo) == 0:
                break
        elif skip_mode == 'unit_Pi_no_p1':
            keep = ~skip_disk_p1(lo, hi, r=1.0 / 18.0) & ~skip_out_unit_P(lo, hi)
            lo = lo[keep]
            hi = hi[keep]
            if len(lo) == 0:
                break
        ok = np.zeros(len(lo), dtype=bool)
        for i in range(0, len(lo), 4096):
            ok[i:i + 4096] = eval_fn(lo[i:i + 4096], hi[i:i + 4096])
        if emit_dir and ok.any():
            for row_lo, row_hi in zip(lo[ok], hi[ok]):
                emitted.append([row_lo.tolist(), row_hi.tolist()])
        acc += int(ok.sum())
        lo = lo[~ok]
        hi = hi[~ok]
        if len(lo) == 0 or len(lo) > max_live:
            break
        w = (hi - lo) * wts
        ax = np.argmax(w, axis=1)
        mid = (lo[np.arange(len(lo)), ax] + hi[np.arange(len(lo)), ax]) / 2.0
        lo1, hi1 = (lo.copy(), hi.copy())
        hi1[np.arange(len(lo)), ax] = mid
        lo2, hi2 = (lo.copy(), hi.copy())
        lo2[np.arange(len(lo)), ax] = mid
        lo = np.vstack([lo1, lo2])
        hi = np.vstack([hi1, hi2])
    if emit_dir and emitted:
        os.makedirs(emit_dir, exist_ok=True)
        with open(os.path.join(emit_dir, f'{tid}.json'), 'w') as bf:
            json.dump({'tid': tid, 'batch': batch, 'boxes': emitted}, bf)
    sample = None
    if len(lo) > 0:
        sample = {'mid': [round(float(x), 5) for x in (lo[0] + hi[0]) / 2], 'w': [round(float(x), 6) for x in hi[0] - lo[0]]}
    return {'tid': tid, 'batch': batch, 'acc': acc, 'left': int(len(lo)), 'sec': round(time.time() - t0, 2), 'sample': sample}

def build_tasks_v3(mode='reopen57', emit_dir=None, skip_in=None, skip_out=None, s3_ball=None):
    tasks = []
    vlo2, vhi2 = prefilter_x7s7()
    chunks4 = np.array_split(np.arange(len(vlo2)), 4)
    if mode == 'smoke':
        tasks.append(('SM_B2_x6_s7', 'B2_MAIN', [[0.75, 0.875, -1.0, 0.0]], [[0.875, 1.0, 0.0, 1.0]], (1, 1, 1, 1), 54, 200000, 'unit_P_no_p1', None, emit_dir))
        tasks.append(('SM_B9_z11_Z11', 'B9_WINF_ZETA', [[0.5, 0.5, 0.0, 0.0]], [[0.875, 1.0, 8.0, 8.0]], (8, 8, 1, 1), 132, 200000, None, s3_ball, emit_dir))
        tasks.append(('SM_B6_OUT_x0s0p00', 'B6_WMID_OUT', [[0.0, 0.0, -1.0, -1.0]], [[0.25, 0.25, 0.0, 0.0]], (0.5, 2.0, 1.0, 1.0), 36, 200000, None, None, emit_dir))
        tasks.append(('SM_B7_q01_X00_sub', 'B7_WINF_BULK', [[0.0, 0.5, -1.0, -1.0]], [[0.25, 0.75, 0.0, 0.0]], (0.5, 1.0, 2.0, 2.0), 40, 200000, None, None, emit_dir))
        tasks.append(('SM_B7_q11_X00_T0', 'B7_WINF_BULK', [[0.5, 0.75, -0.5, -1.0]], [[0.75, 1.0, 0.0, -0.5]], (0.5, 1.0, 2.0, 2.0), 40, 200000, None, None, emit_dir))
        idx_c1 = chunks4[1][:4]
        tasks.append(('SM_B7c_c1_px0py1', 'B7_X7S7_WINF', np.column_stack([vlo2[idx_c1], np.full((len(idx_c1), 2), [-1.0, 0.0])]).tolist(), np.column_stack([vhi2[idx_c1], np.full((len(idx_c1), 2), [0.0, 1.0])]).tolist(), (1, 1, 2, 2), 48, 200000, 'unit_Pi_no_p1', skip_out, emit_dir))
        idx_p1 = np.arange(len(vlo2))[:40]
        tasks.append(('SM_B4_P1_X7S7', 'B4_P1_X7S7', np.column_stack([vlo2[idx_p1], np.full((len(idx_p1), 2), [-1 / 16, -1 / 16])]).tolist(), np.column_stack([vhi2[idx_p1], np.full((len(idx_p1), 2), [1 / 16, 1 / 16])]).tolist(), (2, 2, 1, 1), 34, 200000, None, None, emit_dir))
        return tasks
    if mode == 'reopen57':
        tasks.append(('B2_x6_s7_px0_py1', 'B2_MAIN', [[0.75, 0.875, -1.0, 0.0]], [[0.875, 1.0, 0.0, 1.0]], (1, 1, 1, 1), 54, 400000, 'unit_P_no_p1', None, emit_dir))
        tasks.append(('B9_z11_Z11', 'B9_WINF_ZETA', [[0.5, 0.5, 0.0, 0.0]], [[0.875, 1.0, 8.0, 8.0]], (8, 8, 1, 1), 132, 400000, None, s3_ball, emit_dir))
        b4_open = [(0, 0, 0, 4), (0, 0, 1, 4), (0, 1, 1, 4), (1, 0, 0, 2)]
        px_list = [(-1.0, 0.0), (0.0, 1.0)]
        for ci, ipx, ipy, nsub in b4_open:
            px, py = (px_list[ipx], px_list[ipy])
            sub_chunks = np.array_split(chunks4[ci], nsub)
            for si, idxs in enumerate(sub_chunks):
                M = len(idxs)
                lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [px[0], py[0]])])
                hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [px[1], py[1]])])
                tasks.append((f'B4_c{ci}_px{ipx}_py{ipy}_s{si}', 'B4_X7S7', lo4.tolist(), hi4.tolist(), (2, 2, 1, 1), 58, 400000, 'unit_P_no_p1', skip_in, emit_dir))
        for ix in range(4):
            for is3, ipx, ipy in [(0, 0, 0), (0, 0, 1), (1, 0, 0)]:
                tasks.append((f'B6_OUT_x{ix}_s{is3}_p{ipx}{ipy}', 'B6_WMID_OUT', [[ix / 4, is3 / 4, ipx - 1.0, ipy - 1.0]], [[(ix + 1) / 4, (is3 + 1) / 4, ipx * 1.0, ipy * 1.0]], (0.5, 2.0, 1.0, 1.0), 38, 400000, None, None, emit_dir))
        for x0, x1, s0, s1, tag in [(0.0, 0.5, 0.0, 0.5, 'q00'), (0.5, 0.875, 0.0, 0.5, 'q10'), (0.875, 1.0, 0.0, 0.5, 'q20'), (0.0, 0.5, 0.5, 1.0, 'q01'), (0.5, 0.875, 0.5, 1.0, 'q11'), (0.875, 1.0, 0.5, 0.875, 'q21')]:
            sm = 0.5 * (s0 + s1)
            for ix in range(2):
                for iy in range(2):
                    if tag == 'q01' and ix == 1 and (iy == 1):
                        continue
                    Xr0 = -2.0 + 2.0 * ix
                    Xim0 = -2.0 + 2.0 * iy
                    for js, (sa, sb) in enumerate([(s0, sm), (sm, s1)]):
                        for jx in range(2):
                            for jy in range(2):
                                tasks.append((f'B7_{tag}_X{ix}{iy}_s{js}_{jx}{jy}', 'B7_WINF_BULK', [[x0, sa, Xr0 + jx * 1.0, Xim0 + jy * 1.0]], [[x1, sb, Xr0 + (jx + 1) * 1.0, Xim0 + (jy + 1) * 1.0]], (0.5, 1.0, 2.0, 2.0), 46, 400000, None, None, emit_dir))
        for ci in range(4):
            sub_chunks = np.array_split(chunks4[ci], 6)
            for ipx, px in enumerate(px_list):
                for ipy, py in enumerate(px_list):
                    for si, idxs in enumerate(sub_chunks):
                        M = len(idxs)
                        lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [px[0], py[0]])])
                        hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [px[1], py[1]])])
                        tasks.append((f'B7c_c{ci}_px{ipx}_py{ipy}_s{si}', 'B7_X7S7_WINF', lo4.tolist(), hi4.tolist(), (1, 1, 2, 2), 60, 400000, 'unit_Pi_no_p1', skip_out, emit_dir))
        for ci, idxs in enumerate(chunks4):
            M = len(idxs)
            lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [-1 / 16, -1 / 16])])
            hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [1 / 16, 1 / 16])])
            tasks.append((f'B4_P1_X7S7_c{ci}', 'B4_P1_X7S7', lo4.tolist(), hi4.tolist(), (2, 2, 1, 1), 36, 400000, None, None, emit_dir))
        return tasks
    for ix in range(8):
        for is3 in range(4):
            for ipx in range(2):
                for ipy in range(2):
                    tasks.append((f'B1_x{ix}_s{is3}_px{ipx}_py{ipy}', 'B1_R1', [[ix / 8, is3 / 8, ipx - 1.0, ipy - 1.0]], [[(ix + 1) / 8, (is3 + 1) / 8, ipx * 1.0, ipy * 1.0]], (1, 1, 1, 1), 34, 400000, 'unit_P_no_p1', None, emit_dir))
    for ix in range(8):
        for is3 in range(4, 8):
            if ix == 7 and is3 == 7:
                continue
            for ipx in range(2):
                for ipy in range(2):
                    tasks.append((f'B2_x{ix}_s{is3}_px{ipx}_py{ipy}', 'B2_MAIN', [[ix / 8, is3 / 8, ipx - 1.0, ipy - 1.0]], [[(ix + 1) / 8, (is3 + 1) / 8, ipx * 1.0, ipy * 1.0]], (1, 1, 1, 1), 54, 400000, 'unit_P_no_p1', None, emit_dir))
    for ix in range(4):
        for is3 in range(4):
            if ix == 3 and is3 == 3:
                for k, (x0, x1, s0, s1) in enumerate([(0.75, 0.875, 0.75, 1.0), (0.875, 1.0, 0.75, 0.875)]):
                    tasks.append((f'B3_L{k}', 'B3_P1', [[x0, s0, -1 / 16, -1 / 16]], [[x1, s1, 1 / 16, 1 / 16]], (1, 1, 1, 1), 30, 300000, None, None, emit_dir))
            else:
                tasks.append((f'B3_x{ix}_s{is3}', 'B3_P1', [[ix / 4, is3 / 4, -1 / 16, -1 / 16]], [[(ix + 1) / 4, (is3 + 1) / 4, 1 / 16, 1 / 16]], (1, 1, 1, 1), 30, 300000, None, None, emit_dir))
    tasks.append(('B6_WMID_SM', 'B6_WMID_SM', [[0.0, -0.5, -0.5]], [[1.0, 0.5, 0.5]], (1, 1, 1), 24, 200000, None, None, emit_dir))
    for ix in range(4):
        for is3 in range(2):
            for ipx in range(2):
                for ipy in range(2):
                    tasks.append((f'B6_OUT_x{ix}_s{is3}_p{ipx}{ipy}', 'B6_WMID_OUT', [[ix / 4, is3 / 4, ipx - 1.0, ipy - 1.0]], [[(ix + 1) / 4, (is3 + 1) / 4, ipx * 1.0, ipy * 1.0]], (0.5, 2.0, 1.0, 1.0), 38, 400000, None, None, emit_dir))
    tasks.append(('B8_ANN', 'B8_WINF_ANN', [[0.0, 0.0], [0.875, 0.0]], [[0.875, 1.0], [1.0, 0.875]], (1, 1), 28, 200000, None, None, emit_dir))
    for x0, x1, s0, s1, tag in [(0.0, 0.5, 0.0, 0.5, 'z00'), (0.5, 0.875, 0.0, 0.5, 'z10'), (0.875, 1.0, 0.0, 0.5, 'z20'), (0.0, 0.5, 0.5, 1.0, 'z01'), (0.5, 0.875, 0.5, 1.0, 'z11'), (0.875, 1.0, 0.5, 0.875, 'z21')]:
        for ix in range(2):
            for iy in range(2):
                tasks.append((f'B9_{tag}_Z{ix}{iy}', 'B9_WINF_ZETA', [[x0, s0, -8.0 + 8.0 * ix, -8.0 + 8.0 * iy]], [[x1, s1, 8.0 * ix, 8.0 * iy]], (8, 8, 1, 1), 132, 400000, None, s3_ball, emit_dir))
    px_list = [(-1.0, 0.0), (0.0, 1.0)]
    for ci in range(4):
        sub_chunks = np.array_split(chunks4[ci], 4)
        for ipx, px in enumerate(px_list):
            for ipy, py in enumerate(px_list):
                for si, idxs in enumerate(sub_chunks):
                    M = len(idxs)
                    lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [px[0], py[0]])])
                    hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [px[1], py[1]])])
                    tasks.append((f'B4_c{ci}_px{ipx}_py{ipy}_s{si}', 'B4_X7S7', lo4.tolist(), hi4.tolist(), (2, 2, 1, 1), 58, 400000, 'unit_P_no_p1', skip_in, emit_dir))
    for ci in range(4):
        sub_chunks = np.array_split(chunks4[ci], 6)
        for ipx, px in enumerate(px_list):
            for ipy, py in enumerate(px_list):
                for si, idxs in enumerate(sub_chunks):
                    M = len(idxs)
                    lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [px[0], py[0]])])
                    hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [px[1], py[1]])])
                    tasks.append((f'B7c_c{ci}_px{ipx}_py{ipy}_s{si}', 'B7_X7S7_WINF', lo4.tolist(), hi4.tolist(), (1, 1, 2, 2), 60, 400000, 'unit_Pi_no_p1', skip_out, emit_dir))
    for ci, idxs in enumerate(chunks4):
        M = len(idxs)
        lo4 = np.column_stack([vlo2[idxs], np.full((M, 2), [-1 / 16, -1 / 16])])
        hi4 = np.column_stack([vhi2[idxs], np.full((M, 2), [1 / 16, 1 / 16])])
        tasks.append((f'B4_P1_X7S7_c{ci}', 'B4_P1_X7S7', lo4.tolist(), hi4.tolist(), (2, 2, 1, 1), 36, 400000, None, None, emit_dir))
    for x0, x1, s0, s1, tag in [(0.0, 0.5, 0.0, 0.5, 'q00'), (0.5, 0.875, 0.0, 0.5, 'q10'), (0.875, 1.0, 0.0, 0.5, 'q20'), (0.0, 0.5, 0.5, 1.0, 'q01'), (0.5, 0.875, 0.5, 1.0, 'q11'), (0.875, 1.0, 0.5, 0.875, 'q21')]:
        sm = 0.5 * (s0 + s1)
        for ix in range(2):
            for iy in range(2):
                Xr0 = -2.0 + 2.0 * ix
                Xim0 = -2.0 + 2.0 * iy
                for js, (sa, sb) in enumerate([(s0, sm), (sm, s1)]):
                    for jx in range(2):
                        for jy in range(2):
                            tasks.append((f'B7_{tag}_X{ix}{iy}_s{js}_{jx}{jy}', 'B7_WINF_BULK', [[x0, sa, Xr0 + jx * 1.0, Xim0 + jy * 1.0]], [[x1, sb, Xr0 + (jx + 1) * 1.0, Xim0 + (jy + 1) * 1.0]], (0.5, 1.0, 2.0, 2.0), 46, 400000, None, None, emit_dir))
    return tasks

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', type=str, default='reopen57', choices=['reopen57', 'smoke', 'full'])
    ap.add_argument('--smoke', action='store_true', help='Shortcut for --mode smoke')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--out', type=str, default='sheetW_v3_results.jsonl')
    ap.add_argument('--emit-boxes', type=str, default=None, help='Optional directory to dump accepted box certificates')
    args = ap.parse_args()
    mode = 'smoke' if args.smoke else args.mode
    t0 = time.time()
    print('=== Batch 5 (v3): Verifying ALL local u = omega Z_3 + 7 R9=0 + BOTH s3=1 conj-sym hNI balls ===', flush=True)
    skip_in, skip_out, b5_summary = verify_local_omega_balls_v3()
    s3_ball = verify_s3_1_conjsym_ball()
    b5_summary['b9_s3_1_conjsym_ball'] = s3_ball
    print(f'  skip_in={len(skip_in)} balls, skip_out={len(skip_out)} balls', flush=True)
    print('  B5_LOCAL_OMEGA_V3 summary:', json.dumps(b5_summary), flush=True)
    assert s3_ball.get('ok'), 'B9 s3=1 conj-sym ball failed!'
    assert b5_summary['b4_s3_1_conjsym_ball'].get('ok'), 'B4 s3=1 conj-sym ball failed!'
    assert len(b5_summary['r9_extra_skip_out']) == 2, f"Expected 2 extra R9 skip_out balls, got {b5_summary['r9_extra_skip_out']}"
    tasks = build_tasks_v3(mode=mode, emit_dir=args.emit_boxes, skip_in=skip_in, skip_out=skip_out, s3_ball=s3_ball)
    print(f'=== Launching {len(tasks)} Sheet-W v3 tasks on {args.workers} workers (mode={mode}) ===', flush=True)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    tot_acc = 0
    tot_left = 0
    open_tiles = []
    with open(args.out, 'w') as outf:
        outf.write(json.dumps({'batch': 'B5_LOCAL_OMEGA_V3', 'summary': b5_summary}) + '\n')
        outf.flush()
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(run_tile_v3, t) for t in tasks]
            for fut in as_completed(futs):
                r = fut.result()
                tot_acc += r['acc']
                tot_left += r['left']
                if r['left'] > 0:
                    open_tiles.append(r)
                outf.write(json.dumps(r) + '\n')
                outf.flush()
                print(f"  [{r['tid']:26s}] {r['batch']:12s} ACC={r['acc']:7d} left={r['left']:6d} ({r['sec']:5.2f}s)" + (f" sample={r['sample']}" if r['sample'] else ''), flush=True)
    print(f'=== DONE in {time.time() - t0:.2f}s: tasks={len(tasks)} tot_acc={tot_acc} tot_left={tot_left} open_tiles={len(open_tiles)} ===', flush=True)
    sys.exit(0 if tot_left == 0 else 2)
if __name__ == '__main__':
    main()
