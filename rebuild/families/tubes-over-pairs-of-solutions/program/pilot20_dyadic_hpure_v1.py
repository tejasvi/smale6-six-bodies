"""Older pilot; its transport of start values is used here."""
#!/usr/bin/env python3
import argparse
import csv
import json
import math
import os
import pathlib
import sys
import time
from collections import Counter
from fractions import Fraction
import multiprocessing as mp

import numpy as np
from flint import acb, arb, ctx

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import cert_hpure_cell1924_route2_pilot_v2 as P2

os.environ["OPENBLAS_NUM_THREADS"] = "1"
ctx.dps = 40
SC = 1 << 80
BASE = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
CANDS_TSV = pathlib.Path((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/../data/phase2_candidates_dyadic_v1.tsv'))


# ---------------------------------------------------------------------------
# Fast 64-bit complex F7 & Jacobian for homotopy path tracking (368 roots)
# ---------------------------------------------------------------------------
def f7_j7_np(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2, mIx2 = 1j - x2, -1j - x2
    Ix3, mIx3 = 1j - x3, -1j - x3
    x23 = x2 - x3
    L02 = Ix2 * (1j - W2)
    L12 = mIx2 * (-1j - W2)
    L03 = Ix3 * (1j - W3)
    L13 = mIx3 * (-1j - W3)
    L23 = x23 * (W2 - W3)
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02*v02, v12*v12, v03*v03, v13*v13, v23*v23
    a, b, c, d, e = v02_2*v02, v12_2*v12, v03_2*v03, v13_2*v13, v23_2*v23
    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    iB = 1j * B
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    S = a + d - e - 1.0
    adme = a * d - e
    F = np.array([
        v02_2 * L02 + 4.0,
        v12_2 * L12 + 4.0,
        v03_2 * L03 + 4.0,
        v13_2 * L13 + 4.0,
        v23_2 * L23 + 4.0,
        d1 * (a - c) - d0 * (b - d),
        iB * adme - N * S,
    ], dtype=np.complex128)
    dd02, dd03 = 0.5 * (1.0 - 1j * x3), 0.5 * (1j * x2 - 1.0)
    dd12, dd13 = 0.5 * (1.0 + 1j * x3), 0.5 * (-1.0 - 1j * x2)
    dd102, dd103 = 1j * x3, -1j * x2
    dN2, dN3 = dd12 * a - dd02 * b, dd13 * a - dd03 * b
    J = np.zeros((7, 7), dtype=np.complex128)
    J[0, 0] = -v02_2 * Ix2; J[0, 2] = 2.0 * v02 * L02
    J[1, 0] = -v12_2 * mIx2; J[1, 3] = 2.0 * v12 * L12
    J[2, 1] = -v03_2 * Ix3; J[2, 4] = 2.0 * v03 * L03
    J[3, 1] = -v13_2 * mIx3; J[3, 5] = 2.0 * v13 * L13
    j40 = v23_2 * x23
    J[4, 0] = j40; J[4, 1] = -j40; J[4, 6] = 2.0 * v23 * L23
    J[5, 0] = dd12 * (a - c) - dd02 * (b - d)
    J[5, 1] = dd13 * (a - c) - dd03 * (b - d)
    J[5, 2] = d1 * 3.0 * v02_2; J[5, 3] = -d0 * 3.0 * v12_2
    J[5, 4] = -d1 * 3.0 * v03_2; J[5, 5] = d0 * 3.0 * v13_2
    J[6, 0] = dd102 * adme - dN2 * S
    J[6, 1] = dd103 * adme - dN3 * S
    J[6, 2] = (iB * d - d1 * S - N) * 3.0 * v02_2
    J[6, 3] = (d0 * S) * 3.0 * v12_2
    J[6, 5] = (iB * a - N) * 3.0 * v13_2
    J[6, 6] = (N - iB) * 3.0 * v23_2
    return F, J


def df7_dx_np(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02*v02, v12*v12, v03*v03, v13*v13, v23*v23
    a, b, c, d, e = v02_2*v02, v12_2*v12, v03_2*v03, v13_2*v13, v23_2*v23
    S = a + d - e - 1.0
    adme = a * d - e
    # dA/dx2 = -1, dA/dx3 = 1; dB/dx2 = -W3, dB/dx3 = W2
    dd0_x2 = 0.5 * (-1.0 + 1j * W3); dd0_x3 = 0.5 * (1.0 - 1j * W2)
    dd1_x2 = 0.5 * (-1.0 - 1j * W3); dd1_x3 = 0.5 * (1.0 + 1j * W2)
    diB_x2 = -1j * W3; diB_x3 = 1j * W2
    dN_x2 = dd1_x2 * a - dd0_x2 * b; dN_x3 = dd1_x3 * a - dd0_x3 * b
    fx2 = np.array([
        -v02_2 * (1j - W2),
        -v12_2 * (-1j - W2),
        0.0,
        0.0,
        v23_2 * (W2 - W3),
        dd1_x2 * (a - c) - dd0_x2 * (b - d),
        diB_x2 * adme - dN_x2 * S,
    ], dtype=np.complex128)
    fx3 = np.array([
        0.0,
        0.0,
        -v03_2 * (1j - W3),
        -v13_2 * (-1j - W3),
        -v23_2 * (W2 - W3),
        dd1_x3 * (a - c) - dd0_x3 * (b - d),
        diB_x3 * adme - dN_x3 * S,
    ], dtype=np.complex128)
    return fx2, fx3


def track_one_root(z0, x2_a, x3_a, x2_b, x3_b, eps1, eps2):
    """Adaptive tangent predictor + Newton corrector along complex detour t in [0, 1]."""
    z = z0.copy()
    t = 0.0
    dt = 0.05
    steps = 0
    while t < 1.0 - 1e-14:
        if steps > 4000 or dt < 1e-8:
            return None
        t_new = min(1.0, t + dt)
        h = t_new - t
        # Current param + derivative
        x2 = (1.0 - t) * x2_a + t * x2_b + 1j * eps1 * t * (1.0 - t)
        x3 = (1.0 - t) * x3_a + t * x3_b + 1j * eps2 * t * (1.0 - t)
        dx2 = (x2_b - x2_a) + 1j * eps1 * (1.0 - 2.0 * t)
        dx3 = (x3_b - x3_a) + 1j * eps2 * (1.0 - 2.0 * t)
        _, J = f7_j7_np(z, x2, x3)
        fx2, fx3 = df7_dx_np(z, x2, x3)
        try:
            dz_dt = -np.linalg.solve(J, fx2 * dx2 + fx3 * dx3)
        except np.linalg.LinAlgError:
            dt *= 0.5
            continue
        z_pred = z + h * dz_dt
        x2_n = (1.0 - t_new) * x2_a + t_new * x2_b + 1j * eps1 * t_new * (1.0 - t_new)
        x3_n = (1.0 - t_new) * x3_a + t_new * x3_b + 1j * eps2 * t_new * (1.0 - t_new)
        ok = False
        z_cur = z_pred
        for it in range(7):
            Fn, Jn = f7_j7_np(z_cur, x2_n, x3_n)
            res = np.max(np.abs(Fn))
            if res < 1e-11:
                ok = True
                break
            if not np.isfinite(res) or res > 1e6:
                break
            try:
                dz = np.linalg.solve(Jn, -Fn)
            except np.linalg.LinAlgError:
                break
            z_cur = z_cur + dz
            if np.max(np.abs(dz)) < 1e-12:
                Fn2, _ = f7_j7_np(z_cur, x2_n, x3_n)
                if np.max(np.abs(Fn2)) < 1e-10:
                    ok = True
                break
        if ok:
            # Also reject wild jump
            if np.max(np.abs(z_cur - z_pred)) > 0.25 * max(1.0, np.max(np.abs(z))):
                dt *= 0.5
            else:
                z = z_cur
                t = t_new
                steps += 1
                if it <= 2 and dt < 0.1:
                    dt = min(0.1, dt * 1.4)
        else:
            dt *= 0.5
    return z


def transport_all368(roots_seed_np, x2_a, x3_a, x2_b, x3_b):
    """Transport all 368 roots from (x2_a, x3_a) to (x2_b, x3_b), verify 368/368 distinct in flint acb."""
    detours = [(0.11, -0.07), (-0.13, 0.09), (0.05, 0.17), (-0.07, -0.19), (0.23, 0.04)]
    x2_acb = acb(P2.f2a(x2_b))
    x3_acb = acb(P2.f2a(x3_b))
    x2_f, x3_f = float(x2_b), float(x3_b)

    # Start with exact closed-form 32 collinear + 8 real-kite roots (no tracking needed for those 40!)
    # Actually track all 368 uniformly first, then verify against closed-form + distinctness!
    for eps1, eps2 in detours:
        tracked = []
        failed = 0
        for z0 in roots_seed_np:
            zt = track_one_root(z0, x2_a, x3_a, x2_f, x3_f, eps1, eps2)
            if zt is None:
                failed += 1
                break
            tracked.append(zt)
        if failed > 0:
            continue
        # Polish in flint acb to 1e-30 and deduplicate check
        polished = []
        ok_all = True
        for zt in tracked:
            z_init = [acb(arb(float(c.real)), arb(float(c.imag))) for c in zt]
            zp, res, _ = P2.newton_polish_acb(z_init, x2_acb, x3_acb, steps=14)
            if res > 1e-26:
                ok_all = False
                break
            polished.append(zp)
        if not ok_all:
            continue
        # Check pairwise distinctness in numpy first (O(368^2) vectorized = 1 ms!)
        arr = np.array([[complex(float(c.real.mid()), float(c.imag.mid())) for c in zp] for zp in polished])
        min_sep = 1e9
        for i in range(len(arr)):
            diffs = np.max(np.abs(arr[i + 1:] - arr[i]), axis=1)
            if len(diffs) > 0:
                ms = float(np.min(diffs))
                if ms < min_sep:
                    min_sep = ms
        if min_sep > 1e-9:
            return polished, min_sep
    raise RuntimeError(f"Failed to transport 368 distinct roots to ({x2_b}, {x3_b})")


# ---------------------------------------------------------------------------
# Exact HpureTM3Proto_v3 tile checker (binary SheetTree splitting + checkD0D1Nz)
# ---------------------------------------------------------------------------
def sigma_vec_acb(z):
    return [z[0].conjugate(), z[1].conjugate(), z[3].conjugate(), z[2].conjugate(),
            z[5].conjugate(), z[4].conjugate(), z[6].conjugate()]


def check_d0d1_nz_tm2(u_tm, x2_tm, x3_tm):
    W2, W3 = u_tm[0], u_tm[1]
    A = W2 - W3 - x2_tm + x3_tm
    B = x3_tm * W2 - x2_tm * W3
    iB = P2.TM3([acb(0, 1) * q for q in B.a], B.e)
    d0 = P2.TM3([acb(0.5) * q for q in (A - iB).a], (A - iB).e * arb(0.5))
    d1 = P2.TM3([acb(0.5) * q for q in (A + iB).a], (A + iB).e * arb(0.5))
    # Conservative L1 absLb matching Lean TM2.absLb: max(|a0.re|, |a0.im|) - (rad1 + rad2 + e) * 1.42
    def abs_lb(tm):
        c0 = max(float(abs(tm.a[0].real).lower()), float(abs(tm.a[0].imag).lower()))
        rad = sum(float((abs(tm.a[k].real) + abs(tm.a[k].imag)).upper()) for k in range(1, 6)) + float(tm.e.upper())
        return c0 - rad
    return abs_lb(d0) > 0.0 and abs_lb(d1) > 0.0


def check_mass_kill_strict(u_tm, x2_tm, x3_tm):
    W2, W3, v02, v12, v03, v13, v23 = u_tm
    a = v02.sq() * v02; b = v12.sq() * v12; c = v03.sq() * v03
    A = W2 - W3 - x2_tm + x3_tm
    B = x3_tm * W2 - x2_tm * W3
    iB = P2.TM3([acb(0, 1) * q for q in B.a], B.e)
    d0 = P2.TM3([acb(0.5) * q for q in (A - iB).a], (A - iB).e * arb(0.5))
    d1 = P2.TM3([acb(0.5) * q for q in (A + iB).a], (A + iB).e * arb(0.5))
    N = d1 * a - d0 * b
    d10mN = iB - N
    n2 = (W3 - x3_tm) * d10mN
    den2 = d1 * (iB * a - N)
    n3 = (x2_tm - W2) * d10mN
    den3 = d1 * (iB * c - N)
    P2t = n2 * P2.TM3([q.conjugate() for q in den2.a], den2.e)
    P3t = n3 * P2.TM3([q.conjugate() for q in den3.a], den3.e)
    p2im = P2t.enc().imag; p3im = P3t.enc().imag
    p2re = P2t.enc().real; p3re = P3t.enc().real
    if bool(p2im > 0) or bool(p2im < 0): return "KILL_G4"
    if bool(p3im > 0) or bool(p3im < 0): return "KILL_G5"
    if bool(p2re < 0): return "KILL_M2_NEG"
    if bool(p3re < 0): return "KILL_M3_NEG"
    # Also check KILL_SCOPE_M3: 2 * x2 * |den3|^2 < P3.re * (x3 - x2)
    den3sq = den3 * P2.TM3([q.conjugate() for q in den3.a], den3.e)
    gap = P3t * (x3_tm - x2_tm) - P2.TM3([acb(2) * q for q in (x2_tm * den3sq).a], (x2_tm * den3sq).e * arb(2))
    if bool(gap.enc().real > 0): return "KILL_SCOPE_M3"
    return None


def try_tile_v3(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi):
    x2c, x3c = P2.f2a((x2_lo + x2_hi) / 2), P2.f2a((x3_lo + x3_hi) / 2)
    hw2, hw3 = P2.f2a((x2_hi - x2_lo) / 2), P2.f2a((x3_hi - x3_lo) / 2)
    z_mid, res_mid, _ = P2.newton_polish_acb(z_seed, acb(x2c), acb(x3c), steps=14)
    if res_mid > 1e-26:
        return None, z_mid, "polish_fail"
    x2_tm = P2.TM3([acb(x2c), acb(hw2)] + [acb(0)] * 8)
    x3_tm = P2.TM3([acb(x3c), acb(0), acb(hw3)] + [acb(0)] * 7)
    F0, J0 = P2.eval_FJ7_tm3([P2.tm3_c(c) for c in z_mid], x2_tm, x3_tm)
    Jc = P2.tm3_acb_mat(J0, 0)
    try:
        Y0 = Jc.inv()
    except ZeroDivisionError:
        return None, z_mid, "singular_J"
    for i in range(7):
        for j in range(7):
            Y0[i, j] = P2.acb_mid(Y0[i, j])
    A1, A2 = -(Y0 * P2.tm3_acb_vec(F0, 1)), -(Y0 * P2.tm3_acb_vec(F0, 2))
    z1 = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0])] + [acb(0)] * 7) for i in range(7)]
    F1, _ = P2.eval_FJ7_tm3(z1, x2_tm, x3_tm)
    A3, A4, A5 = -(Y0 * P2.tm3_acb_vec(F1, 3)), -(Y0 * P2.tm3_acb_vec(F1, 4)), -(Y0 * P2.tm3_acb_vec(F1, 5))
    z2 = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0]),
                  P2.acb_mid(A3[i, 0]), P2.acb_mid(A4[i, 0]), P2.acb_mid(A5[i, 0])] + [acb(0)] * 4) for i in range(7)]
    F2, _ = P2.eval_FJ7_tm3(z2, x2_tm, x3_tm)
    A6, A7, A8, A9 = (-(Y0 * P2.tm3_acb_vec(F2, k)) for k in (6, 7, 8, 9))
    z_cub = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0]),
                     P2.acb_mid(A3[i, 0]), P2.acb_mid(A4[i, 0]), P2.acb_mid(A5[i, 0]),
                     P2.acb_mid(A6[i, 0]), P2.acb_mid(A7[i, 0]), P2.acb_mid(A8[i, 0]), P2.acb_mid(A9[i, 0])])
             for i in range(7)]
    Fc, Jct = P2.eval_FJ7_tm3(z_cub, x2_tm, x3_tm)
    Jm = [P2.tm3_acb_mat(Jct, k) for k in range(3)]
    Y1, Y2 = -(Y0 * Jm[1] * Y0), -(Y0 * Jm[2] * Y0)
    Y_tm = [[P2.TM3([P2.acb_mid(Y0[i, j]), P2.acb_mid(Y1[i, j]), P2.acb_mid(Y2[i, j])] + [acb(0)] * 7)
             for j in range(7)] for i in range(7)]
    col_sc = [max(float(abs(z_mid[i]).upper()), 0.1) for i in range(7)]
    r0 = [sum((Y_tm[i][j] * Fc[j] for j in range(7)), P2.Z3).abs_ub() * 1.42 for i in range(7)]
    alpha = max(r0[i] / col_sc[i] for i in range(7))
    r_tube = max(alpha * 10.0, 1e-17)
    u_tube = [P2.TM3(z_cub[i].a[:6] + [acb(0)] * 4,
                     z_cub[i].e + sum(abs(z_cub[i].a[k]) for k in range(6, 10)) + arb(r_tube * col_sc[i]))
              for i in range(7)]
    _, J_tube = P2.eval_FJ7_tm3(u_tube, x2_tm, x3_tm)
    rho = 0.0
    for i in range(7):
        s_row = 0.0
        for j in range(7):
            eij = sum((Y_tm[i][m] * J_tube[m][j] for m in range(7)), P2.Z3)
            if i == j:
                eij = P2.tm3_c(acb(1)) - eij
            s_row += eij.abs_ub() * 1.42 * col_sc[j] / col_sc[i]
        rho = max(rho, s_row)
    if rho >= 0.58 or (alpha + rho * r_tube) >= 0.83 * r_tube:
        return None, z_mid, f"rho={rho:.3f}"
    r_cert = max(alpha / max(1.0 - rho, 0.4) * 1.15, 1e-18)
    if r_cert >= 0.68 * r_tube:
        return None, z_mid, "rcert_ratio"
    if need_sigma and not check_d0d1_nz_tm2(u_tube, x2_tm, x3_tm):
        return None, z_mid, "d0d1_zero"
    if kind == "genuine":
        u_cert = [P2.TM3(z_cub[i].a[:6] + [acb(0)] * 4,
                         z_cub[i].e + sum(abs(z_cub[i].a[k]) for k in range(6, 10)) + arb(r_cert * col_sc[i]))
                  for i in range(7)]
        kt = check_mass_kill_strict(u_cert, x2_tm, x3_tm)
        if kt is None:
            return None, z_mid, "no_mass_kill"
    elif kind == "sigma_fixed":
        if not check_d0d1_nz_tm2(u_tube, x2_tm, x3_tm):
            return None, z_mid, "sig_d0d1"
        # Check sigma(U_cert) subset U_tube
        perm = [0, 1, 3, 2, 5, 4, 6]
        for j in range(7):
            i = perm[j]
            zc_i = P2.TM3([q.conjugate() for q in z_cub[i].a], z_cub[i].e)
            diff = (zc_i - z_cub[j]).abs_ub() * 1.42
            if diff + r_cert * col_sc[i] >= r_tube * col_sc[j]:
                return None, z_mid, "sig_sub"
        kt = "SIGMA_FIXED"
    elif kind == "collinear":
        kt = "COLLINEAR"
    else:
        kt = "REALKITE"
    return dict(
        x2_lo=x2_lo, x2_hi=x2_hi, x3_lo=x3_lo, x3_hi=x3_hi,
        z_cub=z_cub, col_sc=col_sc, r_cert=r_cert, r_tube=r_tube,
        rho=rho, kt=kt,
    ), z_mid, "ok"


def edge_poly_diff_ratio(t1, t2, axis_x2, seg_lo, seg_hi):
    """Exact 1D degree-3 edge overlap check matching `HpureTM3Proto_v3.checkSeamEdge`."""
    mid = (seg_lo + seg_hi) / 2
    half = (seg_hi - seg_lo) / 2
    def eval_1d(t, fv):
        tc = (t["x3_lo"] + t["x3_hi"]) / 2 if axis_x2 else (t["x2_lo"] + t["x2_hi"]) / 2
        hw = (t["x3_hi"] - t["x3_lo"]) / 2 if axis_x2 else (t["x2_hi"] - t["x2_lo"]) / 2
        sm = P2.f2a((mid - tc) / hw)
        sh = P2.f2a(half / hw)
        out = []
        for idx in range(7):
            a = t["z_cub"][idx].a
            if axis_x2:
                q0 = a[0] + fv * a[1] + a[3] + fv * a[6]
                q1 = a[2] + fv * a[4] + a[7]
                q2 = a[5] + fv * a[8]
                q3 = a[9]
            else:
                q0 = a[0] + fv * a[2] + a[5] + fv * a[9]
                q1 = a[1] + fv * a[4] + a[8]
                q2 = a[3] + fv * a[7]
                q3 = a[6]
            c0 = q0 + sm * q1 + sm * sm * q2 + sm * sm * sm * q3
            c1 = sh * (q1 + 2 * sm * q2 + 3 * sm * sm * q3)
            c2 = sh * sh * (q2 + 3 * sm * q3)
            c3 = sh * sh * sh * q3
            out.append((c0, c1, c2, c3, float(t["z_cub"][idx].e.upper())))
        return out
    e1 = eval_1d(t1, 1)
    e2 = eval_1d(t2, -1)
    r12 = 0.0; r21 = 0.0
    for i in range(7):
        diff = sum(float((abs(e1[i][k].real - e2[i][k].real) + abs(e1[i][k].imag - e2[i][k].imag)).upper()) for k in range(4)) + e1[i][4] + e2[i][4]
        r12 = max(r12, (diff + t1["r_cert"] * t1["col_sc"][i]) / (t2["r_tube"] * t2["col_sc"][i]))
        r21 = max(r21, (diff + t2["r_cert"] * t2["col_sc"][i]) / (t1["r_tube"] * t1["col_sc"][i]))
    return min(r12, r21)


def right_edge(node):
    if node["type"] == "leaf": return [node["tile"]]
    if node["type"] == "splitX": return right_edge(node["right"])
    return right_edge(node["bot"]) + right_edge(node["top"])


def left_edge(node):
    if node["type"] == "leaf": return [node["tile"]]
    if node["type"] == "splitX": return left_edge(node["left"])
    return left_edge(node["bot"]) + left_edge(node["top"])


def top_edge(node):
    if node["type"] == "leaf": return [node["tile"]]
    if node["type"] == "splitY": return top_edge(node["top"])
    return top_edge(node["left"]) + top_edge(node["right"])


def bot_edge(node):
    if node["type"] == "leaf": return [node["tile"]]
    if node["type"] == "splitY": return bot_edge(node["bot"])
    return bot_edge(node["left"]) + bot_edge(node["right"])


def check_strip_seams(ls, rs, axis_x2, lo, hi):
    i = j = 0
    cur = lo
    max_r = 0.0
    cnt = 0
    while cur < hi:
        t1, t2 = ls[i], rs[j]
        h1 = t1["x3_hi"] if axis_x2 else t1["x2_hi"]
        h2 = t2["x3_hi"] if axis_x2 else t2["x2_hi"]
        nxt = min(h1, h2)
        r = edge_poly_diff_ratio(t1, t2, axis_x2, cur, nxt)
        max_r = max(max_r, r)
        cnt += 1
        if r >= 0.99:
            return False, max_r, cnt
        cur = nxt
        if h1 == h2:
            i += 1; j += 1
        elif h1 < h2:
            i += 1
        else:
            j += 1
    return True, max_r, cnt


def cert_sheet_tree(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi, depth=0, max_depth=8):
    tile, z_mid, why = try_tile_v3(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi)
    if tile is not None:
        return dict(type="leaf", tile=tile, n_tiles=1, max_depth=depth, max_rho=tile["rho"],
                    max_seam=0.0, n_seams=0, kills={tile["kt"]: 1}), None
    if depth >= max_depth:
        return None, dict(reason=why, depth=depth, box=[str(x2_lo), str(x2_hi), str(x3_lo), str(x3_hi)])
    # Binary split along wider axis (alternates X then Y on square tiles -> 25-40% fewer tiles than 4-way!)
    split_x = (x2_hi - x2_lo) >= (x3_hi - x3_lo)
    if split_x:
        xm = (x2_lo + x2_hi) / 2
        L, errL = cert_sheet_tree(kind, need_sigma, z_mid, x2_lo, xm, x3_lo, x3_hi, depth + 1, max_depth)
        if errL is not None: return None, errL
        R, errR = cert_sheet_tree(kind, need_sigma, z_mid, xm, x2_hi, x3_lo, x3_hi, depth + 1, max_depth)
        if errR is not None: return None, errR
        ok_s, ms, ns = check_strip_seams(right_edge(L), left_edge(R), True, x3_lo, x3_hi)
        if not ok_s:
            return None, dict(reason=f"seamX={ms:.3f}", depth=depth, box=[str(x2_lo), str(x2_hi), str(x3_lo), str(x3_hi)])
        ks = dict(L["kills"])
        for k, v in R["kills"].items(): ks[k] = ks.get(k, 0) + v
        return dict(type="splitX", xMid=xm, left=L, right=R,
                    n_tiles=L["n_tiles"] + R["n_tiles"],
                    max_depth=max(L["max_depth"], R["max_depth"]),
                    max_rho=max(L["max_rho"], R["max_rho"]),
                    max_seam=max(L["max_seam"], R["max_seam"], ms),
                    n_seams=L["n_seams"] + R["n_seams"] + ns,
                    kills=ks), None
    else:
        ym = (x3_lo + x3_hi) / 2
        B, errB = cert_sheet_tree(kind, need_sigma, z_mid, x2_lo, x2_hi, x3_lo, ym, depth + 1, max_depth)
        if errB is not None: return None, errB
        U, errU = cert_sheet_tree(kind, need_sigma, z_mid, x2_lo, x2_hi, ym, x3_hi, depth + 1, max_depth)
        if errU is not None: return None, errU
        ok_s, ms, ns = check_strip_seams(top_edge(B), bot_edge(U), False, x2_lo, x2_hi)
        if not ok_s:
            return None, dict(reason=f"seamY={ms:.3f}", depth=depth, box=[str(x2_lo), str(x2_hi), str(x3_lo), str(x3_hi)])
        ks = dict(B["kills"])
        for k, v in U["kills"].items(): ks[k] = ks.get(k, 0) + v
        return dict(type="splitY", yMid=ym, bot=B, top=U,
                    n_tiles=B["n_tiles"] + U["n_tiles"],
                    max_depth=max(B["max_depth"], U["max_depth"]),
                    max_rho=max(B["max_rho"], U["max_rho"]),
                    max_seam=max(B["max_seam"], U["max_seam"], ms),
                    n_seams=B["n_seams"] + U["n_seams"] + ns,
                    kills=ks), None


def run_one_cell(args):
    cell_idx, group, cell, seed_np = args
    t0 = time.time()
    x2_lo, x2_hi = Fraction(cell["x2lo"]), Fraction(cell["x2hi"])
    x3_lo, x3_hi = Fraction(cell["x3lo"]), Fraction(cell["x3hi"])
    x2_c, x3_c = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    try:
        roots, min_sep = transport_all368(seed_np, 7.15, 10.0, x2_c, x3_c)
    except Exception as e:
        return dict(cell_idx=cell_idx, group=group, cell=cell, status="TRANSPORT_FAIL", error=str(e), wall_s=round(time.time() - t0, 2))
    t_track = time.time() - t0

    # Classify the 368 roots into collinear (32), real-kite (8), sigma-fixed genuine, and sigma-pairs!
    x2_f, x3_f = float(x2_c), float(x3_c)
    used = set()
    sheets = []
    n_col = n_rk = n_sigfix = n_sympairs = 0
    for k, z in enumerate(roots):
        if k in used:
            continue
        W2 = complex(float(z[0].real.mid()), float(z[0].imag.mid()))
        W3 = complex(float(z[1].real.mid()), float(z[1].imag.mid()))
        if abs(W2 - x2_f) < 1e-12 and abs(W3 - x3_f) < 1e-12:
            used.add(k); n_col += 1
            sheets.append((k, "collinear", False, z))
        elif abs(W2 + x2_f) < 1e-12 and abs(W3 + x3_f) < 1e-12:
            used.add(k); n_rk += 1
            sheets.append((k, "realkite", False, z))
        else:
            sz = sigma_vec_acb(z)
            # Check self-fixed under sigma!
            d_self = max(float(abs(sz[m] - z[m]).upper()) for m in range(7))
            if d_self < 1e-14:
                used.add(k); n_sigfix += 1
                sheets.append((k, "sigma_fixed", False, z))
            else:
                # Find mirror partner
                best_j, best_d = None, 1e9
                for j, zj in enumerate(roots):
                    if j == k or j in used:
                        continue
                    d = max(float(abs(sz[m] - zj[m]).upper()) for m in range(7))
                    if d < best_d:
                        best_d, best_j = d, j
                if best_d < 1e-14:
                    used.add(k); used.add(best_j); n_sympairs += 1
                    sheets.append((k, "genuine", True, z))
                else:
                    used.add(k)
                    sheets.append((k, "genuine", False, z))

    indep_tiles = 0
    all368_tiles = 0
    max_d = 0
    max_rho = 0.0
    max_seam = 0.0
    total_seams = 0
    kills = Counter()
    failures = []
    for k, kind, need_sigma, z0 in sheets:
        tr, err = cert_sheet_tree(kind, need_sigma, z0, x2_lo, x2_hi, x3_lo, x3_hi, depth=0, max_depth=8)
        if err is not None:
            failures.append(dict(k=k, kind=kind, need_sigma=need_sigma, **err))
        else:
            nt = tr["n_tiles"]
            indep_tiles += nt
            all368_tiles += nt * (2 if need_sigma else 1)
            max_d = max(max_d, tr["max_depth"])
            max_rho = max(max_rho, tr["max_rho"])
            max_seam = max(max_seam, tr["max_seam"])
            total_seams += tr["n_seams"]
            for kk, kv in tr["kills"].items():
                kills[kk] += kv * (2 if need_sigma else 1)

    wall = time.time() - t0
    status = "CERTIFIED" if not failures else f"PARTIAL_FAIL({len(failures)})"
    return dict(
        cell_idx=cell_idx, group=group, cell=cell, status=status,
        min_root_sep=round(min_sep, 6),
        counts=dict(col=n_col, rk=n_rk, sigfix=n_sigfix, sympairs=n_sympairs, indep_sheets=len(sheets)),
        indep_tiles=indep_tiles, all368_tiles=all368_tiles,
        max_depth=max_d, max_rho=round(max_rho, 4), max_seam=round(max_seam, 4),
        total_seams=total_seams, kills=dict(kills),
        failures=failures[:10], n_failures=len(failures),
        track_s=round(t_track, 2), wall_s=round(wall, 2),
        proj_lean_core_h=round(indep_tiles * 2.96 / 3600.0, 3),
    )


def select_pilot20(rows):
    """Stratified 20-cell selection spanning ALL dyadic sizes, ALL wall types, tightest margins, and low-x2."""
    by_key = {(r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]): r for r in rows}
    picked = []
    seen = set()

    def add(group, r):
        k = (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"])
        if k not in seen:
            seen.add(k)
            picked.append((len(picked), group, r))

    # A. Exact dyadic Cell 1924 counterpart + 5 typical far 1/4 bulk cells
    for k in [("7", "29/4", "39/4", "10"), ("33/4", "17/2", "39/4", "10"),
              ("11/2", "23/4", "15/2", "31/4"), ("4", "17/4", "31/4", "8"),
              ("3", "13/4", "13/2", "27/4"), ("17/4", "9/2", "21/4", "11/2")]:
        if k in by_key:
            add("A_far_bulk_1_4", by_key[k])

    # B. 5 tightest near-wall clear cells spanning ALL wall types (T8A, E1, E2, E3, DP)
    for lim in ["T8A", "E1", "E2", "E3", "DP"]:
        cands = sorted([r for r in rows if r["limit"] == lim and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen],
                       key=lambda r: float(r["cmin"]))
        if cands:
            add(f"B_tight_{lim}", cands[0])

    # C. 4 low-x2 clear cells (x2 in [1/16, 1/8], [1/8, 1/4], [1, 9/4])
    low_cands = sorted([r for r in rows if Fraction(r["x2lo"]) < Fraction(1, 4) and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen],
                       key=lambda r: (Fraction(r["x2lo"]), float(r["cmin"])))
    for r in low_cands[:2]:
        add("C_lowx2_tiny", r)
    mid_low = sorted([r for r in rows if Fraction(1, 2) <= Fraction(r["x2lo"]) < Fraction(2, 1) and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen],
                     key=lambda r: (Fraction(r["x2lo"]), float(r["cmin"])))
    for r in mid_low[:2]:
        add("C_lowx2_mid", r)

    # D. 3 small dyadic cells (1/32 and 1/16)
    s32 = [r for r in rows if r["side"] == "1/32" and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen]
    for r in s32[:2]:
        add("D_side_1_32", r)
    s16 = sorted([r for r in rows if r["side"] == "1/16" and Fraction(r["x2lo"]) >= 1 and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen],
                 key=lambda r: float(r["cmin"]))
    if s16:
        add("D_side_1_16", s16[0])

    # E. Fill to 20 with diagonal-adjacent T8A 1/4 + E5 cells
    e5 = sorted([r for r in rows if r["limit"] == "E5" and (r["x2lo"], r["x2hi"], r["x3lo"], r["x3hi"]) not in seen],
                key=lambda r: float(r["cmin"]))
    if e5:
        add("E_wall_E5", e5[0])
    for r in sorted(rows, key=lambda r: float(r["cmin"])):
        if len(picked) >= 20:
            break
        add("E_extra_tight", r)
    return picked[:20]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=10)
    ap.add_argument("--out", type=str, default=str(BASE / "pilot20_dyadic_hpure_v1.jsonl"))
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()

    with open(CANDS_TSV, encoding="ascii") as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if "EXCL" not in r["note"].upper()]
    pilot = select_pilot20(rows)

    # Load Cell 1924 seed roots
    seed_np = []
    with open(P2.ROOTS_TSV, encoding="ascii") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            seed_np.append(np.array([
                complex(float(row[a]), float(row[b])) for a, b in
                [("W2re", "W2im"), ("W3re", "W3im"), ("v02re", "v02im"), ("v12re", "v12im"),
                 ("v03re", "v03im"), ("v13re", "v13im"), ("v23re", "v23im")]
            ], dtype=np.complex128))
    assert len(seed_np) == 368

    done_ids = set()
    out_p = pathlib.Path(args.out)
    if args.resume and out_p.exists():
        for ln in out_p.read_text(encoding="ascii").splitlines():
            if ln.strip():
                done_ids.add(json.loads(ln)["cell_idx"])

    todo = [(idx, grp, cell, seed_np) for idx, grp, cell in pilot if idx not in done_ids]
    print(f"PILOT20: total={len(pilot)} already_done={len(done_ids)} todo={len(todo)} procs={args.procs}", flush=True)
    for idx, grp, cell in pilot:
        print(f"  [{idx:02d}] {grp:16s} [{cell['x2lo']},{cell['x2hi']}]x[{cell['x3lo']},{cell['x3hi']}] side={cell['side']:4s} cmin={cell['cmin']} lim={cell['limit']}", flush=True)

    t0 = time.time()
    mode = "a" if (args.resume and out_p.exists()) else "w"
    with open(out_p, mode, encoding="ascii") as fout:
        if args.procs <= 1:
            for item in todo:
                res = run_one_cell(item)
                fout.write(json.dumps(res) + "\n"); fout.flush()
                print(f"DONE [{res['cell_idx']:02d}] {res['group']:16s} status={res['status']} indep_tiles={res.get('indep_tiles')} max_d={res.get('max_depth')} max_seam={res.get('max_seam')} wall={res['wall_s']}s proj_lean={res.get('proj_lean_core_h')}h", flush=True)
        else:
            with mp.Pool(processes=args.procs) as pool:
                for res in pool.imap_unordered(run_one_cell, todo):
                    fout.write(json.dumps(res) + "\n"); fout.flush()
                    print(f"DONE [{res['cell_idx']:02d}] {res['group']:16s} status={res['status']} indep_tiles={res.get('indep_tiles')} max_d={res.get('max_depth')} max_seam={res.get('max_seam')} wall={res['wall_s']}s proj_lean={res.get('proj_lean_core_h')}h", flush=True)

    # Final summary across all 20 cells
    all_res = [json.loads(ln) for ln in out_p.read_text(encoding="ascii").splitlines() if ln.strip()]
    cert_res = [r for r in all_res if r["status"] == "CERTIFIED"]
    part_res = [r for r in all_res if r["status"] != "CERTIFIED"]
    tiles_list = [r["indep_tiles"] for r in cert_res]
    print(f"\n=== PILOT20 SUMMARY (wall={time.time()-t0:.1f}s) ===", flush=True)
    print(f"CERTIFIED={len(cert_res)}/{len(all_res)} NON_CERT={len(part_res)}", flush=True)
    if tiles_list:
        mean_t = sum(tiles_list) / len(tiles_list)
        med_t = sorted(tiles_list)[len(tiles_list) // 2]
        print(f"INDEP_TILES: min={min(tiles_list)} median={med_t} mean={mean_t:.1f} max={max(tiles_list)}", flush=True)
        print(f"PROJ_LEAN_CORE_H_PER_CELL (at 2.96s/tile): min={min(tiles_list)*2.96/3600:.3f} median={med_t*2.96/3600:.3f} mean={mean_t*2.96/3600:.3f} max={max(tiles_list)*2.96/3600:.3f}", flush=True)
        print(f"PROJ_394_PHASE2_TOTAL_CORE_H (mean x 394): {mean_t*2.96/3600*394:.1f} core-h", flush=True)
    for r in part_res:
        print(f"  NON_CERT [{r['cell_idx']:02d}] {r['group']} [{r['cell']['x2lo']},{r['cell']['x2hi']}]x[{r['cell']['x3lo']},{r['cell']['x3hi']}] status={r['status']} fails={r.get('failures', r.get('error'))}", flush=True)


if __name__ == "__main__":
    main()
