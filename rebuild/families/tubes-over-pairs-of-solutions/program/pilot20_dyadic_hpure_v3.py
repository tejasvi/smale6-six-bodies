"""Older pilot, third form; its conversion of binary fractions to integers is used here."""
#!/usr/bin/env python3
import argparse
import csv
import json
import math
import multiprocessing as mp
import os
import pathlib
import sys
import time
from collections import Counter
from fractions import Fraction

import numpy as np
from flint import acb, arb, ctx

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import cert_hpure_cell1924_route2_pilot_v2 as P2
import pilot20_dyadic_hpure_v1 as P1
import pilot20_dyadic_hpure_v2 as P2V
import gen_hpure_tm3_proto_bench_v2 as G2

os.environ["OPENBLAS_NUM_THREADS"] = "1"
ctx.dps = 40
SC = 1 << 80
BASE = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
CANDS_TSV = pathlib.Path((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/../data/phase2_candidates_dyadic_v1.tsv'))


def transport_all368_v3(seed_np, x2_b, x3_b):
    x2_f, x3_f = float(x2_b), float(x3_b)
    out, min_sep = P2V.transport_np_stage(seed_np, 7.15, 10.0, x2_f, x3_f)
    if out is None:
        for xm, ym in [(7.0, 8.2), (6.5, 7.8), (5.5, 9.0), (4.0, 8.0), (2.5, 6.0), (3.5, 4.5)]:
            mid_out, _ = P2V.transport_np_stage(seed_np, 7.15, 10.0, xm, ym)
            if mid_out is None:
                continue
            out, min_sep = P2V.transport_np_stage(mid_out, xm, ym, x2_f, x3_f)
            if out is not None:
                break
    if out is None:
        raise RuntimeError(f"Failed log-space transport to ({x2_b}, {x3_b})")
    x2_acb, x3_acb = acb(P2.f2a(x2_b)), acb(P2.f2a(x3_b))
    polished = []
    for zt in out:
        z_init = [acb(arb(float(c.real)), arb(float(c.imag))) for c in zt]
        zp, res, _ = P2.newton_polish_acb(z_init, x2_acb, x3_acb, steps=14)
        if res > 1e-26:
            raise RuntimeError(f"Polish residual {res} at ({x2_b}, {x3_b})")
        polished.append(zp)
    arr = np.array([[complex(float(c.real.mid()), float(c.imag.mid())) for c in zp] for zp in polished])
    min_sep = min(float(np.min(np.max(np.abs(arr[i + 1:] - arr[i]), axis=1))) for i in range(len(arr) - 1))
    if min_sep <= 1e-9:
        raise RuntimeError(f"Merged roots min_sep={min_sep} at ({x2_b}, {x3_b})")
    return polished, min_sep


def try_tile_v3_clean(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi, rt_mult=12.0):
    x2c, x3c = P2.f2a((x2_lo + x2_hi) / 2), P2.f2a((x3_lo + x3_hi) / 2)
    hw2, hw3 = P2.f2a((x2_hi - x2_lo) / 2), P2.f2a((x3_hi - x3_lo) / 2)
    z_mid, res_mid, _ = P2.newton_polish_acb(z_seed, acb(x2c), acb(x3c), steps=14)
    if res_mid > 1e-26:
        return None, None, z_mid, "polish_fail"
    x2_tm = P2.TM3([acb(x2c), acb(hw2)] + [acb(0)] * 8)
    x3_tm = P2.TM3([acb(x3c), acb(0), acb(hw3)] + [acb(0)] * 7)
    F0, J0 = P2.eval_FJ7_tm3([P2.tm3_c(c) for c in z_mid], x2_tm, x3_tm)
    Jc = P2.tm3_acb_mat(J0, 0)
    try:
        Y0 = Jc.inv()
    except ZeroDivisionError:
        return None, None, z_mid, "singular_J"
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
    r0 = [sum((Y_tm[i][j] * Fc[j] for j in range(7)), P2.Z3).abs_ub() * 2.10 for i in range(7)]
    # Smooth baseline scale * clamped Perron-Frobenius adjustment -> continuous across adjacent tiles (zero seam blowups!)
    base_sc = [max(float(abs(z_mid[i]).upper()), 0.1) for i in range(7)]
    col_sc = list(base_sc)
    for it_pf in range(2):
        alpha = max(r0[i] / col_sc[i] for i in range(7))
        r_tube = max(alpha * max(rt_mult, 16.0), 1e-17)
        u_tube = [P2.TM3(z_cub[i].a[:6] + [acb(0)] * 4,
                         z_cub[i].e + sum(abs(z_cub[i].a[k]) for k in range(6, 10)) + arb(r_tube * col_sc[i]))
                  for i in range(7)]
        _, J_tube = P2.eval_FJ7_tm3(u_tube, x2_tm, x3_tm)
        M = np.zeros((7, 7), dtype=np.float64)
        for i in range(7):
            for j in range(7):
                eij = sum((Y_tm[i][m] * J_tube[m][j] for m in range(7)), P2.Z3)
                if i == j:
                    eij = P2.tm3_c(acb(1)) - eij
                M[i, j] = eij.abs_ub() * 2.10
        rho = max(float(sum(M[i, j] * col_sc[j] for j in range(7)) / col_sc[i]) for i in range(7))
        if rho < 0.50 and (alpha * 2.2 + rho * r_tube) < 0.78 * r_tube:
            break
        if it_pf == 0:
            # Smooth PF adjustment in base_sc-normalized coordinates, clamped to [0.25, 4.0]
            M_sc = np.array([[M[i, j] * base_sc[j] / base_sc[i] for j in range(7)] for i in range(7)])
            v_pf = P2V.pf_scale(M_sc)
            v_med = float(np.median(v_pf)) if float(np.median(v_pf)) > 0 else 1.0
            col_sc = [base_sc[i] * max(0.25, min(4.0, float(v_pf[i]) / v_med)) for i in range(7)]
    if rho >= 0.52 or (alpha * 2.2 + rho * r_tube) >= 0.80 * r_tube:
        return None, z_cub, z_mid, f"rho={rho:.3f}"
    r_cert = max(alpha * 3.5 / max(1.0 - rho, 0.4), 1e-18)
    if r_cert >= 0.65 * r_tube:
        return None, z_cub, z_mid, "rcert_ratio"
    if need_sigma and not P1.check_d0d1_nz_tm2(u_tube, x2_tm, x3_tm):
        return None, z_cub, z_mid, "d0d1_zero"
    if kind == "genuine":
        u_cert = [P2.TM3(z_cub[i].a[:6] + [acb(0)] * 4,
                         z_cub[i].e + sum(abs(z_cub[i].a[k]) for k in range(6, 10)) + arb(r_cert * col_sc[i]))
                  for i in range(7)]
        kt = P1.check_mass_kill_strict(u_cert, x2_tm, x3_tm)
        if kt is None:
            return None, z_cub, z_mid, "no_mass_kill"
    elif kind == "sigma_fixed":
        if not P1.check_d0d1_nz_tm2(u_tube, x2_tm, x3_tm):
            return None, z_cub, z_mid, "sig_d0d1"
        perm = [0, 1, 3, 2, 5, 4, 6]
        for j in range(7):
            i = perm[j]
            zc_i = P2.TM3([q.conjugate() for q in z_cub[i].a], z_cub[i].e)
            if (zc_i - z_cub[j]).abs_ub() * 1.42 + r_cert * col_sc[i] >= r_tube * col_sc[j]:
                return None, z_cub, z_mid, "sig_sub"
        kt = "SIGMA_FIXED"
    elif kind == "collinear":
        kt = "COLLINEAR"
    else:
        kt = "REALKITE"
    return dict(
        x2_lo=x2_lo, x2_hi=x2_hi, x3_lo=x3_lo, x3_hi=x3_hi,
        z_cub=z_cub, col_sc=col_sc, r_cert=r_cert, r_tube=r_tube,
        rho=rho, kt=kt,
        Y_lin=[[(Y_tm[i][j].a[0], Y_tm[i][j].a[1], Y_tm[i][j].a[2]) for j in range(7)] for i in range(7)],
        kill_kind={"genuine": 0, "collinear": 1, "realkite": 2, "sigma_fixed": 3}[kind],
    ), z_cub, z_mid, "ok"


def cert_sheet_tree_v3(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi,
                       depth=0, max_depth=14, budget=None, force_split=False):
    if budget is None:
        budget = [256]
    if budget[0] <= 0:
        return None, dict(reason="tile_budget_256", depth=depth, box=[str(x2_lo), str(x2_hi), str(x3_lo), str(x3_hi)])
    budget[0] -= 1
    tile, z_cub, z_mid, why = try_tile_v3_clean(kind, need_sigma, z_seed, x2_lo, x2_hi, x3_lo, x3_hi)
    if tile is not None and not force_split:
        return dict(type="leaf", tile=tile, n_tiles=1, max_depth=depth, max_rho=tile["rho"],
                    max_seam=0.0, n_seams=0, kills={tile["kt"]: 1}), None
    if depth >= max_depth:
        return None, dict(reason=why, depth=depth, box=[str(x2_lo), str(x2_hi), str(x3_lo), str(x3_hi)])
    dx, dy = x2_hi - x2_lo, x3_hi - x3_lo
    if dx >= 4 * dy:
        split_x = True
    elif dy >= 4 * dx:
        split_x = False
    elif z_cub is not None:
        ux = max(float(abs(z_cub[i].a[1]).upper() + abs(z_cub[i].a[3]).upper() + abs(z_cub[i].a[6]).upper()) for i in range(7))
        uy = max(float(abs(z_cub[i].a[2]).upper() + abs(z_cub[i].a[5]).upper() + abs(z_cub[i].a[9]).upper()) for i in range(7))
        split_x = ux >= uy
    else:
        split_x = dx >= dy
    if split_x:
        xm = (x2_lo + x2_hi) / 2
        zL = P2V.eval_z_cub_pt(z_cub, -0.5, 0.0) if z_cub is not None else z_mid
        zR = P2V.eval_z_cub_pt(z_cub, 0.5, 0.0) if z_cub is not None else z_mid
        L, errL = cert_sheet_tree_v3(kind, need_sigma, zL, x2_lo, xm, x3_lo, x3_hi, depth + 1, max_depth, budget)
        if errL is not None: return None, errL
        R, errR = cert_sheet_tree_v3(kind, need_sigma, zR, xm, x2_hi, x3_lo, x3_hi, depth + 1, max_depth, budget)
        if errR is not None: return None, errR
        ok_s, ms, ns = P1.check_strip_seams(P1.right_edge(L), P1.left_edge(R), True, x3_lo, x3_hi)
        if not ok_s and depth + 1 < max_depth:
            # Seam retry: refine BOTH sides by 1 level (cuts alpha by 16x -> seam < 0.15!)
            L, errL = cert_sheet_tree_v3(kind, need_sigma, zL, x2_lo, xm, x3_lo, x3_hi, depth + 1, max_depth, budget, force_split=(L["type"] == "leaf"))
            if errL is not None: return None, errL
            R, errR = cert_sheet_tree_v3(kind, need_sigma, zR, xm, x2_hi, x3_lo, x3_hi, depth + 1, max_depth, budget, force_split=(R["type"] == "leaf"))
            if errR is not None: return None, errR
            ok_s, ms, ns = P1.check_strip_seams(P1.right_edge(L), P1.left_edge(R), True, x3_lo, x3_hi)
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
        zB = P2V.eval_z_cub_pt(z_cub, 0.0, -0.5) if z_cub is not None else z_mid
        zU = P2V.eval_z_cub_pt(z_cub, 0.0, 0.5) if z_cub is not None else z_mid
        B, errB = cert_sheet_tree_v3(kind, need_sigma, zB, x2_lo, x2_hi, x3_lo, ym, depth + 1, max_depth, budget)
        if errB is not None: return None, errB
        U, errU = cert_sheet_tree_v3(kind, need_sigma, zU, x2_lo, x2_hi, ym, x3_hi, depth + 1, max_depth, budget)
        if errU is not None: return None, errU
        ok_s, ms, ns = P1.check_strip_seams(P1.top_edge(B), P1.bot_edge(U), False, x2_lo, x2_hi)
        if not ok_s and depth + 1 < max_depth:
            B, errB = cert_sheet_tree_v3(kind, need_sigma, zB, x2_lo, x2_hi, x3_lo, ym, depth + 1, max_depth, budget, force_split=(B["type"] == "leaf"))
            if errB is not None: return None, errB
            U, errU = cert_sheet_tree_v3(kind, need_sigma, zU, x2_lo, x2_hi, ym, x3_hi, depth + 1, max_depth, budget, force_split=(U["type"] == "leaf"))
            if errU is not None: return None, errU
            ok_s, ms, ns = P1.check_strip_seams(P1.top_edge(B), P1.bot_edge(U), False, x2_lo, x2_hi)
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


def run_one_cell_v3(args):
    cell_idx, group, cell, seed_np = args
    t0 = time.time()
    x2_lo, x2_hi = Fraction(cell["x2lo"]), Fraction(cell["x2hi"])
    x3_lo, x3_hi = Fraction(cell["x3lo"]), Fraction(cell["x3hi"])
    x2_c, x3_c = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    try:
        roots, min_sep = transport_all368_v3(seed_np, x2_c, x3_c)
    except Exception as e:
        return dict(cell_idx=cell_idx, group=group, cell=cell, status="TRANSPORT_FAIL", error=str(e), wall_s=round(time.time() - t0, 2))
    t_track = time.time() - t0

    x2_f, x3_f = float(x2_c), float(x3_c)
    used = set(); sheets = []
    n_col = n_rk = n_sigfix = n_sympairs = 0
    for k, z in enumerate(roots):
        if k in used: continue
        W2 = complex(float(z[0].real.mid()), float(z[0].imag.mid()))
        W3 = complex(float(z[1].real.mid()), float(z[1].imag.mid()))
        if abs(W2 - x2_f) < 1e-12 and abs(W3 - x3_f) < 1e-12:
            used.add(k); n_col += 1; sheets.append((k, "collinear", False, z))
        elif abs(W2 + x2_f) < 1e-12 and abs(W3 + x3_f) < 1e-12:
            used.add(k); n_rk += 1; sheets.append((k, "realkite", False, z))
        else:
            sz = P1.sigma_vec_acb(z)
            if max(float(abs(sz[m] - z[m]).upper()) for m in range(7)) < 1e-14:
                used.add(k); n_sigfix += 1; sheets.append((k, "sigma_fixed", False, z))
            else:
                best_j, best_d = None, 1e9
                for j, zj in enumerate(roots):
                    if j == k or j in used: continue
                    d = max(float(abs(sz[m] - zj[m]).upper()) for m in range(7))
                    if d < best_d: best_d, best_j = d, j
                if best_d < 1e-14:
                    used.add(k); used.add(best_j); n_sympairs += 1
                    sheets.append((k, "genuine", True, z))
                else:
                    used.add(k); sheets.append((k, "genuine", False, z))

    indep_tiles = 0; all368_tiles = 0; max_d = 0; max_rho = 0.0; max_seam = 0.0; total_seams = 0
    kills = Counter(); failures = []; top_sheets = []
    for k, kind, need_sigma, z0 in sheets:
        tr, err = cert_sheet_tree_v3(kind, need_sigma, z0, x2_lo, x2_hi, x3_lo, x3_hi, depth=0, max_depth=14, budget=[128])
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
            top_sheets.append((nt, k, kind, tr["max_depth"]))
            for kk, kv in tr["kills"].items():
                kills[kk] += kv * (2 if need_sigma else 1)
    top_sheets.sort(reverse=True)
    wall = time.time() - t0
    status = "CERTIFIED" if not failures else f"PARTIAL_FAIL({len(failures)})"
    return dict(
        cell_idx=cell_idx, group=group, cell=cell, status=status,
        min_root_sep=round(min_sep, 6),
        counts=dict(col=n_col, rk=n_rk, sigfix=n_sigfix, sympairs=n_sympairs, indep_sheets=len(sheets)),
        indep_tiles=indep_tiles, all368_tiles=all368_tiles,
        max_depth=max_d, max_rho=round(max_rho, 4), max_seam=round(max_seam, 4),
        total_seams=total_seams, kills=dict(kills),
        top5_sheets=top_sheets[:5],
        failures=failures[:10], n_failures=len(failures),
        track_s=round(t_track, 2), wall_s=round(wall, 2),
        proj_lean_core_h=round(indep_tiles * 2.96 / 3600.0, 3),
    )


def frac_exact_i80(f: Fraction) -> int:
    num = f.numerator * SC
    assert num % f.denominator == 0, f"Non-dyadic fraction {f}"
    return num // f.denominator


def fmt_tile_v3(tile: dict) -> str:
    x2c = frac_exact_i80((tile["x2_lo"] + tile["x2_hi"]) / 2)
    hw2 = frac_exact_i80((tile["x2_hi"] - tile["x2_lo"]) / 2)
    x3c = frac_exact_i80((tile["x3_lo"] + tile["x3_hi"]) / 2)
    hw3 = frac_exact_i80((tile["x3_hi"] - tile["x3_lo"]) / 2)
    d = dict(
        x2c=x2c, hw2=hw2, x3c=x3c, hw3=hw3,
        zCub=tile["z_cub"], Y=tile["Y_lin"],
        rCert=G2.arb_to_i80_ceil(arb(tile["r_cert"])),
        rTube=G2.arb_to_i80_ceil(arb(tile["r_tube"])),
        sc=[G2.arb_to_i80_round(arb(s)) for s in tile["col_sc"]],
        killKind=tile["kill_kind"],
    )
    return G2.fmt_tile(d)


def fmt_sheet_tree(node: dict, tile_defs: list, prefix: str) -> str:
    if node["type"] == "leaf":
        idx = len(tile_defs)
        tname = f"{prefix}_t{idx}"
        tile_defs.append((tname, fmt_tile_v3(node["tile"])))
        return f"(SheetTree.leaf {tname})"
    if node["type"] == "splitX":
        xm = frac_exact_i80(node["xMid"])
        L = fmt_sheet_tree(node["left"], tile_defs, prefix)
        R = fmt_sheet_tree(node["right"], tile_defs, prefix)
        return f"(SheetTree.splitX ({xm}) {L} {R})"
    ym = frac_exact_i80(node["yMid"])
    B = fmt_sheet_tree(node["bot"], tile_defs, prefix)
    U = fmt_sheet_tree(node["top"], tile_defs, prefix)
    return f"(SheetTree.splitY ({ym}) {B} {U})"


def emit_lean_dyadic_shard_bench(seed_np):
    """Emit a real 30-tile pure-Init Lean 4.35 shard + multi-tile T-junction `SheetTree.checkCover`
    benchmark from dyadic Cell [7, 29/4] x [39/4, 10] (`HpureDyadicShardBench_v1.lean`)."""
    x2_lo, x2_hi = Fraction(7), Fraction(29, 4)
    x3_lo, x3_hi = Fraction(39, 4), Fraction(10)
    x2_c, x3_c = (x2_lo + x2_hi) / 2, (x3_lo + x3_hi) / 2
    roots, _ = transport_all368_v3(seed_np, x2_c, x3_c)
    x2_f, x3_f = float(x2_c), float(x3_c)
    used = set(); sheets = []
    for k, z in enumerate(roots):
        if k in used: continue
        W2, W3 = complex(float(z[0].real.mid()), float(z[0].imag.mid())), complex(float(z[1].real.mid()), float(z[1].imag.mid()))
        if abs(W2 - x2_f) < 1e-12 and abs(W3 - x3_f) < 1e-12: used.add(k); sheets.append((k, "collinear", False, z))
        elif abs(W2 + x2_f) < 1e-12 and abs(W3 + x3_f) < 1e-12: used.add(k); sheets.append((k, "realkite", False, z))
        else:
            sz = P1.sigma_vec_acb(z)
            bj = min((j for j in range(len(roots)) if j != k and j not in used),
                     key=lambda j: max(float(abs(sz[m] - roots[j][m]).upper()) for m in range(7)))
            used.add(k); used.add(bj); sheets.append((k, "genuine", True, z))
    # Collect ~30 tiles across multiple real SheetTrees (including multi-tile uneven T-junction trees!)
    picked = []
    tot_tiles = 0
    for k, kind, ns, z0 in sheets:
        tr, err = cert_sheet_tree_v3(kind, ns, z0, x2_lo, x2_hi, x3_lo, x3_hi, max_depth=12, budget=[128])
        assert err is None, f"Unexpected err on [7,29/4]x[39/4,10] k={k}: {err}"
        if tr["n_tiles"] >= 3 and tr["n_tiles"] <= 16 and tot_tiles + tr["n_tiles"] <= 32:
            picked.append((k, kind, ns, tr))
            tot_tiles += tr["n_tiles"]
        if tot_tiles >= 25:
            break
    xLo_i, xHi_i = frac_exact_i80(x2_lo), frac_exact_i80(x2_hi)
    yLo_i, yHi_i = frac_exact_i80(x3_lo), frac_exact_i80(x3_hi)
    lines = [
        "import HpureTM3Cover_v3",
        "",
        "namespace HpureDyadicShardBenchV1",
        "open HpureTM3ProtoV3",
        "",
    ]
    thms = []
    for idx, (k, kind, ns, tr) in enumerate(picked):
        tile_defs = []
        tree_expr = fmt_sheet_tree(tr, tile_defs, f"s{k}")
        for tname, tdef in tile_defs:
            lines.append(f"def {tname} : TileCert :=\n{tdef}\n")
        lines.append(f"def tree_{k} : SheetTree := {tree_expr}\n")
        ns_str = "true" if ns else "false"
        lines.append(
            f"theorem sheet_{k}_cover_ok : tree_{k}.checkCover ({xLo_i}) ({xHi_i}) ({yLo_i}) ({yHi_i}) {ns_str} = true := by decide +kernel\n"
        )
        thms.append((k, kind, ns, tr["n_tiles"], tr["n_seams"], tr["max_depth"], f"HpureDyadicShardBenchV1.sheet_{k}_cover_ok"))
    lines.append("end HpureDyadicShardBenchV1\n")
    out_lean = BASE / "HpureDyadicShardBench_v1.lean"
    out_lean.write_text("\n".join(lines), encoding="ascii")
    print(f"EMITTED {out_lean} with {len(picked)} SheetTrees, {tot_tiles} total tiles: {thms}", flush=True)
    return thms


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=16)
    ap.add_argument("--out", type=str, default=str(BASE / "pilot20_dyadic_hpure_v3.jsonl"))
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--emit-lean-demo", action="store_true")
    args = ap.parse_args()

    seed_np = []
    with open(P2.ROOTS_TSV, encoding="ascii") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            seed_np.append(np.array([
                complex(float(row[a]), float(row[b])) for a, b in
                [("W2re", "W2im"), ("W3re", "W3im"), ("v02re", "v02im"), ("v12re", "v12im"),
                 ("v03re", "v03im"), ("v13re", "v13im"), ("v23re", "v23im")]
            ], dtype=np.complex128))
    assert len(seed_np) == 368

    if args.emit_lean_demo:
        emit_lean_dyadic_shard_bench(seed_np)
        return

    with open(CANDS_TSV, encoding="ascii") as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if "EXCL" not in r["note"].upper()]
    pilot = P1.select_pilot20(rows)

    done_ids = set()
    out_p = pathlib.Path(args.out)
    if args.resume and out_p.exists():
        for ln in out_p.read_text(encoding="ascii").splitlines():
            if ln.strip():
                done_ids.add(json.loads(ln)["cell_idx"])

    todo = [(idx, grp, cell, seed_np) for idx, grp, cell in pilot if idx not in done_ids]
    print(f"PILOT20_V3: total={len(pilot)} already_done={len(done_ids)} todo={len(todo)} procs={args.procs}", flush=True)

    t0 = time.time()
    mode = "a" if (args.resume and out_p.exists()) else "w"
    with open(out_p, mode, encoding="ascii") as fout:
        with mp.Pool(processes=args.procs) as pool:
            for res in pool.imap_unordered(run_one_cell_v3, todo):
                fout.write(json.dumps(res) + "\n"); fout.flush()
                fails = res.get("failures", [])
                n_seam = sum(1 for f in fails if str(f.get("reason", "")).startswith("seam"))
                n_fold = len(fails) - n_seam
                print(
                    f"DONE [{res['cell_idx']:02d}] {res['group']:16s} status={res['status']:16s} "
                    f"tiles={res.get('indep_tiles')} sigfix={res.get('counts',{}).get('sigfix')} "
                    f"max_d={res.get('max_depth')} seam={res.get('max_seam')} seam_f={n_seam} fold_f={n_fold} "
                    f"wall={res['wall_s']}s proj_lean={res.get('proj_lean_core_h')}h",
                    flush=True,
                )

    all_res = sorted([json.loads(ln) for ln in out_p.read_text(encoding="ascii").splitlines() if ln.strip()],
                     key=lambda x: x["cell_idx"])
    cert_res = [r for r in all_res if r["status"] == "CERTIFIED"]
    part_res = [r for r in all_res if r["status"] != "CERTIFIED"]
    tiles_list = [r["indep_tiles"] for r in cert_res]
    print(f"\n=== PILOT20_V3 SUMMARY (wall={time.time()-t0:.1f}s) ===", flush=True)
    print(f"CERTIFIED={len(cert_res)}/{len(all_res)} NON_CERT={len(part_res)}", flush=True)
    if tiles_list:
        mean_t = sum(tiles_list) / len(tiles_list)
        med_t = sorted(tiles_list)[len(tiles_list) // 2]
        print(f"INDEP_TILES (CERTIFIED): min={min(tiles_list)} median={med_t} mean={mean_t:.1f} max={max(tiles_list)}", flush=True)
        print(f"PROJ_LEAN_CORE_H_PER_CELL (2.96s/tile): min={min(tiles_list)*2.96/3600:.3f} median={med_t*2.96/3600:.3f} mean={mean_t*2.96/3600:.3f} max={max(tiles_list)*2.96/3600:.3f}", flush=True)
    for r in part_res:
        print(f"  NON_CERT [{r['cell_idx']:02d}] {r['group']} [{r['cell']['x2lo']},{r['cell']['x2hi']}]x[{r['cell']['x3lo']},{r['cell']['x3hi']}] status={r['status']} fails={r.get('failures', r.get('error'))[:3]}", flush=True)


if __name__ == "__main__":
    main()
