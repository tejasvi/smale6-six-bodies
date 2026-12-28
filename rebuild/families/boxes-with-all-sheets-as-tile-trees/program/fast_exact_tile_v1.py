from fractions import Fraction
import pilot20_dyadic_hpure_v1 as P1
from flint import ctx
import math
import numpy as np
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
ctx.dps = 40
def np_tm3_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 = a
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 = b
    return np.array([a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a2 * b0, a0 * b3 + a1 * b1 + a3 * b0, a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0, a0 * b5 + a2 * b2 + a5 * b0, a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0, a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0, a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0, a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0], dtype=np.complex128)
def np_eval_F7_tm3(z: np.ndarray, x2: np.ndarray, x3: np.ndarray) -> np.ndarray:
    W2, W3, v02, v12, v03, v13, v23 = (z[0], z[1], z[2], z[3], z[4], z[5], z[6])
    I_c = np.zeros(10, dtype=np.complex128)
    I_c[0] = 1j
    mI_c = np.zeros(10, dtype=np.complex128)
    mI_c[0] = -1j
    FOUR = np.zeros(10, dtype=np.complex128)
    FOUR[0] = 4.0
    ONE = np.zeros(10, dtype=np.complex128)
    ONE[0] = 1.0
    v02_2 = np_tm3_mul(v02, v02)
    v12_2 = np_tm3_mul(v12, v12)
    v03_2 = np_tm3_mul(v03, v03)
    v13_2 = np_tm3_mul(v13, v13)
    v23_2 = np_tm3_mul(v23, v23)
    a = np_tm3_mul(v02_2, v02)
    b = np_tm3_mul(v12_2, v12)
    c = np_tm3_mul(v03_2, v03)
    d = np_tm3_mul(v13_2, v13)
    e = np_tm3_mul(v23_2, v23)
    F0 = np_tm3_mul(v02_2, np_tm3_mul(I_c - x2, I_c - W2)) + FOUR
    F1 = np_tm3_mul(v12_2, np_tm3_mul(mI_c - x2, mI_c - W2)) + FOUR
    F2 = np_tm3_mul(v03_2, np_tm3_mul(I_c - x3, I_c - W3)) + FOUR
    F3 = np_tm3_mul(v13_2, np_tm3_mul(mI_c - x3, mI_c - W3)) + FOUR
    F4 = np_tm3_mul(v23_2, np_tm3_mul(x2 - x3, W2 - W3)) + FOUR
    A = W2 - W3 - x2 + x3
    iB = 1j * (np_tm3_mul(x3, W2) - np_tm3_mul(x2, W3))
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = np_tm3_mul(d1, a) - np_tm3_mul(d0, b)
    F5 = np_tm3_mul(d1, a - c) - np_tm3_mul(d0, b - d)
    F6 = np_tm3_mul(iB, np_tm3_mul(a, d) - e) - np_tm3_mul(N, a + d - e - ONE)
    return np.stack([F0, F1, F2, F3, F4, F5, F6], axis=0)
def np_eval_J_lin(z: np.ndarray, x2: np.ndarray, x3: np.ndarray):

    def mul1(p, q):
        return np.array([p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[0] * q[2] + p[2] * q[0]], dtype=np.complex128)
    W2, W3, v02, v12, v03, v13, v23 = [z[i, :3] for i in range(7)]
    x2l, x3l = (x2[:3], x3[:3])
    I1 = np.array([1j, 0j, 0j])
    mI1 = np.array([-1j, 0j, 0j])
    O1 = np.array([1.0 + 0j, 0j, 0j])
    Ix2, mIx2 = (I1 - x2l, mI1 - x2l)
    Ix3, mIx3 = (I1 - x3l, mI1 - x3l)
    x23 = x2l - x3l
    L02 = mul1(Ix2, I1 - W2)
    L12 = mul1(mIx2, mI1 - W2)
    L03 = mul1(Ix3, I1 - W3)
    L13 = mul1(mIx3, mI1 - W3)
    L23 = mul1(x23, W2 - W3)
    v02_2 = mul1(v02, v02)
    v12_2 = mul1(v12, v12)
    v03_2 = mul1(v03, v03)
    v13_2 = mul1(v13, v13)
    v23_2 = mul1(v23, v23)
    a = mul1(v02_2, v02)
    b = mul1(v12_2, v12)
    c = mul1(v03_2, v03)
    d = mul1(v13_2, v13)
    e = mul1(v23_2, v23)
    A = W2 - W3 - x2l + x3l
    iB = 1j * (mul1(x3l, W2) - mul1(x2l, W3))
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = mul1(d1, a) - mul1(d0, b)
    S = a + d - e - O1
    adme = mul1(a, d) - e
    dd12 = 0.5 * (O1 + 1j * x3l)
    dd02 = 0.5 * (O1 - 1j * x3l)
    dd13 = 0.5 * (-O1 - 1j * x2l)
    dd03 = 0.5 * (-O1 + 1j * x2l)
    dd102 = 1j * x3l
    dd103 = -1j * x2l
    dN2 = mul1(dd12, a) - mul1(dd02, b)
    dN3 = mul1(dd13, a) - mul1(dd03, b)
    t02, t12, t03, t13, t23 = (3 * v02_2, 3 * v12_2, 3 * v03_2, 3 * v13_2, 3 * v23_2)
    j40 = mul1(v23_2, x23)
    J = np.zeros((7, 7, 3), dtype=np.complex128)
    J[0, 0] = -mul1(v02_2, Ix2)
    J[0, 2] = mul1(2 * v02, L02)
    J[1, 0] = -mul1(v12_2, mIx2)
    J[1, 3] = mul1(2 * v12, L12)
    J[2, 1] = -mul1(v03_2, Ix3)
    J[2, 4] = mul1(2 * v03, L03)
    J[3, 1] = -mul1(v13_2, mIx3)
    J[3, 5] = mul1(2 * v13, L13)
    J[4, 0] = j40
    J[4, 1] = -j40
    J[4, 6] = mul1(2 * v23, L23)
    J[5, 0] = mul1(dd12, a - c) - mul1(dd02, b - d)
    J[5, 1] = mul1(dd13, a - c) - mul1(dd03, b - d)
    J[5, 2] = mul1(d1, t02)
    J[5, 3] = -mul1(d0, t12)
    J[5, 4] = -mul1(d1, t03)
    J[5, 5] = mul1(d0, t13)
    J[6, 0] = mul1(dd102, adme) - mul1(dN2, S)
    J[6, 1] = mul1(dd103, adme) - mul1(dN3, S)
    J[6, 2] = mul1(mul1(iB, d) - mul1(d1, S) - N, t02)
    J[6, 3] = mul1(mul1(d0, S), t12)
    J[6, 5] = mul1(mul1(iB, a) - N, t13)
    J[6, 6] = mul1(N - iB, t23)
    return (J[:, :, 0], J[:, :, 1], J[:, :, 2])
def f64_to_i80(x: float) -> int:
    if x == 0.0:
        return 0
    m, e = math.frexp(x)
    mi = int(round(m * (1 << 53)))
    sh = e + 27
    if sh >= 0:
        return mi << sh
    else:
        return mi + (1 << -sh - 1) >> -sh
def c128_to_c80(z: complex):
    return (f64_to_i80(z.real), f64_to_i80(z.imag))
def build_witness_fast(z_seed_np: np.ndarray, x2_lo: Fraction, x2_hi: Fraction, x3_lo: Fraction, x3_hi: Fraction):
    x2c_f, x3c_f = ((x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2)
    hw2_f, hw3_f = ((x2_hi - x2_lo) / 2, (x3_hi - x3_lo) / 2)
    x2c, x3c, hw2, hw3 = (float(x2c_f), float(x3c_f), float(hw2_f), float(hw3_f))
    zm = z_seed_np.copy()
    ok_p = False
    for _ in range(12):
        F, J = P1.f7_j7_np(zm, x2c, x3c)
        try:
            dz = np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            return (None, None, None, zm, 'singJ')
        zm = zm - dz
        if np.max(np.abs(dz)) < 1e-13 * (1.0 + np.max(np.abs(zm))):
            ok_p = True
            break
    if not ok_p:
        return (None, None, None, zm, 'polish')
    _, Jc = P1.f7_j7_np(zm, x2c, x3c)
    try:
        Y0 = np.linalg.inv(Jc)
    except np.linalg.LinAlgError:
        return (None, None, None, zm, 'singJ')
    x2_t = np.zeros(10, dtype=np.complex128)
    x2_t[0] = x2c
    x2_t[1] = hw2
    x3_t = np.zeros(10, dtype=np.complex128)
    x3_t[0] = x3c
    x3_t[2] = hw3
    z_cub = np.zeros((7, 10), dtype=np.complex128)
    z_cub[:, 0] = zm
    F0 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 1] = -(Y0 @ F0[:, 1])
    z_cub[:, 2] = -(Y0 @ F0[:, 2])
    F1 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 3] = -(Y0 @ F1[:, 3])
    z_cub[:, 4] = -(Y0 @ F1[:, 4])
    z_cub[:, 5] = -(Y0 @ F1[:, 5])
    F2 = np_eval_F7_tm3(z_cub, x2_t, x3_t)
    z_cub[:, 6] = -(Y0 @ F2[:, 6])
    z_cub[:, 7] = -(Y0 @ F2[:, 7])
    z_cub[:, 8] = -(Y0 @ F2[:, 8])
    z_cub[:, 9] = -(Y0 @ F2[:, 9])
    _, J1, J2 = np_eval_J_lin(z_cub, x2_t, x3_t)
    Y1 = -(Y0 @ J1 @ Y0)
    Y2 = -(Y0 @ J2 @ Y0)
    z_cub_i = [([c128_to_c80(z_cub[i, m]) for m in range(10)], 0) for i in range(7)]
    Y_lin_i = [[(c128_to_c80(Y0[i, j]), c128_to_c80(Y1[i, j]), c128_to_c80(Y2[i, j])) for j in range(7)] for i in range(7)]
    return (z_cub_i, Y_lin_i, z_cub, zm, 'ok')
def build_sheets_np(roots_np, x2_lo, x2_hi, x3_lo, x3_hi):
    x2_f, x3_f = (float((x2_lo + x2_hi) / 2), float((x3_lo + x3_hi) / 2))
    used = set()
    sheets = []
    for k in range(368):
        if k in used:
            continue
        z = roots_np[k]
        if abs(z[0] - x2_f) < 1e-10 and abs(z[1] - x3_f) < 1e-10:
            used.add(k)
            sheets.append((k, 'collinear', False, z))
        elif abs(z[0] + x2_f) < 1e-10 and abs(z[1] + x3_f) < 1e-10:
            used.add(k)
            sheets.append((k, 'realkite', False, z))
        else:
            sz = np.array([z[0].conjugate(), z[1].conjugate(), z[3].conjugate(), z[2].conjugate(), z[5].conjugate(), z[4].conjugate(), z[6].conjugate()], dtype=np.complex128)
            if float(np.max(np.abs(sz - z))) < 1e-09:
                used.add(k)
                sheets.append((k, 'sigma_fixed', False, z))
            else:
                bj = min((j for j in range(368) if j != k and j not in used), key=lambda j: float(np.max(np.abs(sz - roots_np[j]))))
                used.add(k)
                used.add(bj)
                sheets.append((k, 'genuine', True, z))
    return sheets
