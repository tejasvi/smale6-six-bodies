import argparse
import json
import multiprocessing as mp
import os
import sys
import time
import numpy as np
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
KIT_ROOT = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import run_sheetW_bf2_complete_v3 as v3
import sheetW_btree_core_v1 as core
import sheetW_witness_v2 as wit
core.ORACLE_BIN = os.environ.get('SHEETW_ORACLE_BIN', os.path.join(KIT_ROOT, 'oracle', 'sheetW_oracle_v7'))

def fast_eval_B4P1_OUT_v3(lo, hi):
    d = v3.build_u_corner_v3(lo, hi)
    N = d['N']
    one = d['one']
    if d['early_out'].all():
        return d['early_out']
    epc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rep = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + v3.R_MUL) + v3.R_TINY
    ep = v3.tm_var(3, epc, rep.astype(complex))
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
    M2hX13 = v3.tm_mul(M2, hX13)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    P = v3.tm_add(one, ep)
    P2 = v3.tm_mul(P, P)
    P3 = v3.tm_mul(P2, P)
    ep2 = v3.tm_mul(ep, ep)
    D12_e = v3.tm_add(v3.tm_const(2.0, N), ep)
    D12 = v3.tm_mul(ep, D12_e)
    P3m1_e = v3.tm_add(v3.tm_const(3.0, N), v3.tm_add(v3.tm_sc(ep, 3.0), ep2))
    rq = v3.tm_add(M, v3.tm_mul(v3.tm_mul(s33W, ep), P3m1_e))
    s33Wc = s33W.c[0]
    Mc = M.c[0]
    p3m1c = 3.0 + 3.0 * epc + epc ** 2
    dQ0 = s33Wc * p3m1c / np.where(np.abs(Mc) > 1e-12, 3.0 * Mc, 1.0)
    for _ in range(8):
        f = Mc * (3 * dQ0 + 3 * epc * dQ0 ** 2 + epc ** 2 * dQ0 ** 3) - s33Wc * p3m1c
        fp = Mc * (3 + 6 * epc * dQ0 + 3 * epc ** 2 * dQ0 ** 2)
        dQ0 -= f / np.where(np.abs(fp) > 1e-12, fp, 1.0)
    fp = Mc * (3 + 6 * epc * dQ0 + 3 * epc ** 2 * dQ0 ** 2)
    YdQ = np.where(np.abs(fp) > 1e-12, 1.0 / np.where(np.abs(fp) > 1e-12, fp, 1.0), 0.0)
    dQ, okQ = v3.tm_root_quad([v3.tm_neg(v3.tm_mul(s33W, P3m1_e)), v3.tm_sc(M, 3.0), v3.tm_sc(v3.tm_mul(M, ep), 3.0), v3.tm_mul(M, ep2)], dQ0, YdQ)
    Q0 = v3.tm_add(one, v3.tm_mul(ep, dQ))
    p3_p = v3.tm_mul(u3, P)
    p3 = v3.tm_mul(p3_p, P2)
    u3x3_P = v3.tm_mul(v3.tm_mul(u3, x3), P)
    R21_c = v3.tm_mul(v3.tm_mul(msum, s32W2), D12)
    R21_ce = v3.tm_mul(v3.tm_mul(msum, s32W2), D12_e)
    msM2 = v3.tm_mul(msum, M2)
    R23_0 = v3.tm_sub(one_p_s32, u3x3_P)
    R23_q = v3.tm_mul(a23, M3)
    C12_p_c = v3.tm_neg(v3.tm_mul(W2hX12, rq))
    C12_c = v3.tm_mul(C12_p_c, P2)
    M2rq = v3.tm_mul(M2, rq)
    P2M2 = v3.tm_mul(P2, M2)
    P2M2p3 = v3.tm_mul(P2M2, p3)
    diff13T_pe = v3.tm_mul(v3.tm_mul(v3.tm_mul(x22s34, M2hX13), s33W), v3.tm_mul(P, D12_e))
    all_ok = d['ok_base'] & okQ
    for b in range(3):
        if b == 0:
            Q = Q0
            Q2 = v3.tm_mul(Q, Q)
            D13_e = v3.tm_mul(dQ, v3.tm_add(Q, one))
            D13 = v3.tm_mul(ep, D13_e)
            D23_e = v3.tm_mul(v3.tm_sub(dQ, one), v3.tm_add(Q, P))
            D23 = v3.tm_mul(ep, D23_e)
            r21_e = v3.tm_mul(R21_ce, Q2)
            r22p_e = v3.tm_mul(msM2, D13_e)
            r2_3p = v3.tm_mul(Q2, v3.tm_add(R23_0, v3.tm_mul(R23_q, Q)))
            r2b_e = v3.tm_add(v3.tm_mul(v3.tm_mul(x3, D12_e), Q2), v3.tm_mul(P2, D13_e))
            m13_e = v3.tm_sub(v3.tm_mul(hX12, v3.tm_mul(P2, r2_3p)), v3.tm_mul(v3.tm_mul(x22s34, ep), r21_e))
            m23p = v3.tm_sub(v3.tm_mul(hX13, r2_3p), v3.tm_mul(v3.tm_mul(x22s34, ep), r22p_e))
            m1b_e = v3.tm_sub(v3.tm_mul(hX12, r2b_e), v3.tm_mul(x22s34, r21_e))
            m2b_e = v3.tm_sub(v3.tm_mul(hX13, r2b_e), v3.tm_mul(v3.tm_mul(x22s34, P2), r22p_e))
            m3b_red = v3.tm_sub(v3.tm_mul(ep, r2b_e), v3.tm_mul(P2, r2_3p))
            c13_e = v3.tm_mul(v3.tm_add(v3.tm_mul(M, D13_e), v3.tm_mul(v3.tm_mul(s33W, P3m1_e), Q2)), M2hX13)
            t33 = v3.tm_sub(v3.tm_mul(M2rq, D23), P2M2p3)
            Q12_e2 = v3.tm_sub(v3.tm_add(v3.tm_sub(v3.tm_mul(M2hX13, v3.tm_mul(v3.tm_add(v3.tm_mul(v3.tm_mul(s33W, P), D23_e), v3.tm_mul(p3, D13_e)), r2b_e)), v3.tm_mul(P2M2, v3.tm_mul(D13_e, m23p))), v3.tm_mul(x22s34, v3.tm_mul(v3.tm_mul(t33, D13_e), r22p_e))), v3.tm_mul(v3.tm_mul(c13_e, D23_e), r2_3p))
            r31_e = v3.tm_add(v3.tm_mul(C12_c, D23_e), v3.tm_mul(v3.tm_mul(x22s34, G1), v3.tm_mul(P2, D12_e)))
            Q13_e = v3.tm_sub(v3.tm_mul(v3.tm_mul(t33, D12_e), v3.tm_mul(ep, m1b_e)), v3.tm_sub(v3.tm_mul(r31_e, m3b_red), v3.tm_mul(v3.tm_mul(P2M2, D12_e), m13_e)))
            c12_e = v3.tm_mul(C12_p_c, D13_e)
            c13_0e2 = v3.tm_mul(c13_e, D12_e)
            cT22_e2 = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, M2rq), v3.tm_mul(v3.tm_mul(D12_e, D13_e), v3.tm_mul(ep, r22p_e))), v3.tm_mul(c13_0e2, r2_3p))
            partM_e2 = v3.tm_sub(v3.tm_add(v3.tm_mul(v3.tm_mul(c12_e, P2), m23p), v3.tm_add(v3.tm_mul(diff13T_pe, r21_e), v3.tm_mul(hX12, cT22_e2))), v3.tm_mul(p3_p, v3.tm_sub(v3.tm_mul(v3.tm_mul(c12_e, P2), m2b_e), v3.tm_mul(v3.tm_mul(c13_0e2, ep), m1b_e))))
            partG_e2 = v3.tm_add(v3.tm_mul(diff13T_pe, r2b_e), v3.tm_mul(x22s34, cT22_e2))
            P23_e2 = v3.tm_add(v3.tm_mul(M2, partM_e2), v3.tm_mul(G1, partG_e2))
            K12_b0 = v3.tm_mul(v3.tm_mul(v3.tm_mul(rq, rq), v3.tm_pow(hX12, 3)), v3.tm_mul(v3.tm_pow(D12_e, 5), v3.tm_mul(Q12_e2, Q12_e2)))
            K13_b0 = v3.tm_mul(v3.tm_mul(v3.tm_mul(s36W2, v3.tm_pow(hX13, 3)), P2), v3.tm_mul(v3.tm_pow(D13_e, 5), v3.tm_mul(Q13_e, Q13_e)))
            K12_23 = v3.tm_mul(x24s38W4M4, K12_b0)
            K23_b0 = v3.tm_mul(v3.tm_mul(hX23, v3.tm_pow(D23_e, 5)), v3.tm_mul(P23_e2, P23_e2))
            killed = v3.tm_nz(v3.tm_sub(K12_b0, K13_b0)) | v3.tm_nz(v3.tm_sub(K12_23, K23_b0)) | v3.tm_nz(v3.tm_sub(v3.tm_mul(x24s38W4M4, K13_b0), K23_b0))
        else:
            Q = v3.tm_mul_unit(v3.OM1 if b == 1 else v3.OM2, Q0)
            Q2 = v3.tm_mul(Q, Q)
            D13 = v3.tm_sub(Q2, one)
            D23 = v3.tm_sub(Q2, P2)
            r2_1 = v3.tm_mul(R21_c, Q2)
            r2_2p = v3.tm_mul(msM2, D13)
            r2_2 = v3.tm_mul(P2, r2_2p)
            r2_3p = v3.tm_mul(Q2, v3.tm_add(R23_0, v3.tm_mul(R23_q, Q)))
            r2_3 = v3.tm_mul(P2, r2_3p)
            r2_b = v3.tm_add(v3.tm_mul(v3.tm_mul(x3, D12), Q2), v3.tm_mul(P2, D13))
            m13 = v3.tm_sub(v3.tm_mul(hX12, r2_3), v3.tm_mul(x22s34, r2_1))
            m23p = v3.tm_sub(v3.tm_mul(hX13, r2_3p), v3.tm_mul(x22s34, r2_2p))
            m23 = v3.tm_mul(P2, m23p)
            m1b = v3.tm_sub(v3.tm_mul(hX12, r2_b), v3.tm_mul(x22s34, r2_1))
            m2b = v3.tm_sub(v3.tm_mul(hX13, r2_b), v3.tm_mul(x22s34, r2_2))
            m3b_red = v3.tm_sub(r2_b, r2_3)
            c13_d12 = v3.tm_mul(v3.tm_sub(v3.tm_mul(rq, Q2), one), M2hX13)
            r32_d12 = v3.tm_mul(c13_d12, D23)
            t33 = v3.tm_sub(v3.tm_mul(M2rq, D23), P2M2p3)
            Q12_p = v3.tm_sub(v3.tm_add(v3.tm_sub(v3.tm_mul(M2hX13, v3.tm_mul(v3.tm_add(v3.tm_mul(v3.tm_mul(s33W, P), D23), v3.tm_mul(p3, D13)), r2_b)), v3.tm_mul(P2M2, v3.tm_mul(D13, m23p))), v3.tm_mul(x22s34, v3.tm_mul(v3.tm_mul(t33, D13), r2_2p))), v3.tm_mul(r32_d12, r2_3p))
            r31_d13 = v3.tm_add(v3.tm_mul(C12_c, D23), v3.tm_mul(v3.tm_mul(x22s34, G1), v3.tm_mul(P2, D12)))
            Q13 = v3.tm_sub(v3.tm_mul(v3.tm_mul(t33, D12), m1b), v3.tm_add(v3.tm_mul(r31_d13, m3b_red), v3.tm_mul(v3.tm_neg(v3.tm_mul(P2M2, D12)), m13)))
            c12_p = v3.tm_mul(C12_p_c, D13)
            c12_0 = v3.tm_mul(c12_p, P2)
            c13_0 = v3.tm_mul(c13_d12, D12)
            cT22 = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, M2rq), v3.tm_mul(v3.tm_mul(D12, D13), r2_2p)), v3.tm_mul(c13_0, r2_3p))
            diff13T_p = v3.tm_mul(ep, diff13T_pe)
            partM = v3.tm_sub(v3.tm_add(v3.tm_add(v3.tm_mul(c12_p, m23), v3.tm_mul(diff13T_p, r2_1)), v3.tm_mul(hX12, cT22)), v3.tm_mul(p3_p, v3.tm_sub(v3.tm_mul(c12_0, m2b), v3.tm_mul(c13_0, m1b))))
            partG = v3.tm_add(v3.tm_mul(diff13T_p, r2_b), v3.tm_mul(x22s34, cT22))
            P23_p = v3.tm_add(v3.tm_mul(M2, partM), v3.tm_mul(G1, partG))
            K12_13 = v3.tm_mul(v3.tm_mul(v3.tm_mul(rq, rq), v3.tm_pow(hX12, 3)), v3.tm_mul(v3.tm_pow(D12, 5), v3.tm_mul(Q12_p, Q12_p)))
            K13_13 = v3.tm_mul(v3.tm_mul(v3.tm_mul(s36W2, v3.tm_pow(hX13, 3)), P2), v3.tm_mul(v3.tm_pow(D13, 5), v3.tm_mul(Q13, Q13)))
            K12_23 = v3.tm_mul(x24s38W4M4, K12_13)
            K23_23 = v3.tm_mul(v3.tm_mul(hX23, v3.tm_pow(D23, 5)), v3.tm_mul(P23_p, P23_p))
            killed = v3.tm_nz(v3.tm_sub(K12_13, K13_13)) | v3.tm_nz(v3.tm_sub(K12_23, K23_23)) | v3.tm_nz(v3.tm_sub(v3.tm_mul(x24s38W4M4, K13_13), K23_23))
        all_ok = all_ok & killed
    return d['early_out'] | all_ok
CHART_CFG = {'B8': ([0, 1], (1.0, 1.0, 0.0, 0.0), wit.fast_eval_B8, wit.build_wit_B8, 'B8', 40, False), 'B6SM': ([0, 2, 3], (1.0, 0.0, 1.0, 1.0), wit.fast_eval_B6SM, wit.build_wit_B6SM, 'B6SM', 40, False), 'B3P1': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B3P1, wit.build_wit_B3P1, 'B3P1_AUTO', 60, False), 'B4P1_B12': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B4P1_B12, wit.build_wit_B4P1_B12, 'B4P1_B12_AUTO', 80, False), 'B4P1_OUT': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), fast_eval_B4P1_OUT_v3, wit.build_wit_B4P1_OUT, 'B4P1_OUT_AUTO', 90, True), 'B1': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B1, wit.build_wit_B1, 'B1_AUTO', 70, False), 'B6OUT': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B6OUT, wit.build_wit_B6OUT, 'B6OUT_AUTO', 80, False), 'B9': ([0, 1, 2, 3], (8.0, 8.0, 1.0, 1.0), wit.fast_eval_B9_v2, wit.build_wit_B9_v2, 'B9_AUTO', 140, False), 'B2': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B2, wit.build_wit_B2_v2, 'B2_AUTO', 80, False), 'B4': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B4, wit.build_wit_B4_v2, 'B4_AUTO', 115, True), 'B7C': ([0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), wit.fast_eval_B7C, wit.build_wit_B7C_v2, 'B7C_AUTO', 115, True), 'B7BULK': ([0, 1, 2, 3], (0.5, 2.0, 2.0, 2.0), wit.fast_eval_B7BULK_v2, wit.build_wit_B7BULK_v2, 'B7BULK_AUTO', 100, False)}

def build_ucorner_2d_prefilter(chart, root_box, bw, otag, max_u_w=core.S64 // 32, p_split_depth=0):
    root_node = core.BNode('cut', tag=0)
    frontier = [(root_box, root_node)]
    early_leaves = []
    live_u_tiles = []
    for depth in range(20):
        if not frontier:
            break
        boxes = [bx for bx, _ in frontier]
        certs, qlines = bw(boxes)
        valid_pos = [j for j, q in enumerate(qlines) if q is not None]
        is_early = {}
        if valid_pos:
            ores = core.call_oracle([qlines[j] for j in valid_pos], max_workers=16)
            for j, r in zip(valid_pos, ores):
                parts = r.split()
                if parts and parts[0] == '1':
                    mvals = [int(x) for x in parts[1:]]
                    if mvals[0] >= 1:
                        is_early[j] = core.apply_oracle_modes(otag, certs[j], mvals)
        next_front = []
        for j, (bx, nd) in enumerate(frontier):
            if j in is_early:
                nd.kind = 'leaf'
                nd.cert = is_early[j]
                early_leaves.append((bx, nd))
            elif max(bx[1] - bx[0], bx[3] - bx[2]) <= max_u_w:
                live_u_tiles.append((bx, nd))
            else:
                ax = 0 if bx[1] - bx[0] >= bx[3] - bx[2] else 1
                mid = (bx[2 * ax] + bx[2 * ax + 1]) // 2
                ln = core.BNode('cut', tag=0)
                rn = core.BNode('cut', tag=0)
                nd.kind = 'split'
                nd.ax = ax
                nd.mid = mid
                nd.l = ln
                nd.r = rn
                next_front.append((core.left_box(bx, ax, mid), ln))
                next_front.append((core.right_box(bx, ax, mid), rn))
        frontier = next_front
    tiles = []

    def _split_p(bx, nd, d):
        ct = core.find_cut_tag(chart, bx)
        if ct is not None:
            res = core.call_oracle([f'CUT {chart} {ct} ' + ' '.join((str(v) for v in bx))], max_workers=1)
            if res[0] == '1':
                nd.kind = 'cut'
                nd.tag = ct
                return
        if d == 0:
            tid = len(tiles)
            tiles.append((tid, bx))
            nd.kind = 'tile'
            nd.cert = tid
            return
        ax = 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3
        mid = (bx[2 * ax] + bx[2 * ax + 1]) // 2
        ln = core.BNode('cut', tag=0)
        rn = core.BNode('cut', tag=0)
        nd.kind = 'split'
        nd.ax = ax
        nd.mid = mid
        nd.l = ln
        nd.r = rn
        _split_p(core.left_box(bx, ax, mid), ln, d - 1)
        _split_p(core.right_box(bx, ax, mid), rn, d - 1)
    for bx, nd in live_u_tiles:
        _split_p(bx, nd, p_split_depth)
    return (root_node, early_leaves, tiles)

def build_top_tiles(chart, root_box, active_axes, sw, depth):
    tiles = []

    def _rec(bx, d):
        ct = core.find_cut_tag(chart, bx)
        if ct is not None:
            res = core.call_oracle([f'CUT {chart} {ct} ' + ' '.join((str(v) for v in bx))], max_workers=1)
            if res[0] == '1':
                return core.BNode('cut', tag=ct)
        if d == 0:
            tid = len(tiles)
            tiles.append((tid, bx))
            return core.BNode('tile', cert=tid)
        best_ax = active_axes[0]
        best_sc = -1.0
        for ax in active_axes:
            span = bx[2 * ax + 1] - bx[2 * ax]
            if span >= 2:
                sc = float(span) * sw[ax]
                if sc > best_sc:
                    best_sc = sc
                    best_ax = ax
        mid = (bx[2 * best_ax] + bx[2 * best_ax + 1]) // 2
        ln = _rec(core.left_box(bx, best_ax, mid), d - 1)
        rn = _rec(core.right_box(bx, best_ax, mid), d - 1)
        return core.BNode('split', ax=best_ax, mid=mid, l=ln, r=rn)
    return (_rec(root_box, depth), tiles)

def _solve_one_tile(args):
    chart, tid, bx, max_leaves_per_shard, out_dir = args
    axes, sw, fe, bw, otag, md, _ = CHART_CFG[chart]
    orig_call = core.call_oracle
    core.call_oracle = lambda lines, max_workers=1: orig_call(lines, max_workers=1)
    t0 = time.time()
    tree, nopen, nleaves, ncuts, nofail = core.run_exact_btree_bfs(chart, bx, axes, sw, fe, bw, otag, max_depth=md, max_open=400000, verbose=True)
    dt = time.time() - t0
    if nopen > 0:
        return dict(tid=tid, open=nopen, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=[], top_node=None)
    tile_top, shards = core.split_tree_into_shards(tree, bx, max_leaves=max_leaves_per_shard)
    shard_recs = []
    for si, (sbx, snd) in enumerate(shards):
        mname = f'Shard_{chart}_t{tid:03d}_{si:03d}'
        nc, nch = core.write_shard_lean(os.path.join(out_dir, f'{mname}.lean'), mname, chart, sbx, snd, chunk_size=10)
        shard_recs.append((mname, sbx, nc, nch))
    return dict(tid=tid, open=0, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=shard_recs, top_node=tile_top)

def _stitch_and_emit_early(skel, bx, chart, tile_top_map, tile_shards_map, out_dir, early_counter, all_shards):
    if skel.kind == 'cut':
        return skel
    elif skel.kind == 'tile':
        tid = skel.cert
        all_shards.extend(tile_shards_map[tid])
        return tile_top_map[tid]
    elif skel.kind == 'leaf':
        idx = early_counter[0]
        early_counter[0] += 1
        mname = f'Shard_{chart}_e{idx:04d}'
        nc, nch = core.write_shard_lean(os.path.join(out_dir, f'{mname}.lean'), mname, chart, bx, skel, chunk_size=10)
        all_shards.append((mname, bx, nc, nch))
        return core.BNode('leaf')
    else:

        def _has_tile(nd):
            if nd.kind == 'tile':
                return True
            if nd.kind == 'split':
                return _has_tile(nd.l) or _has_tile(nd.r)
            return False
        if not _has_tile(skel):
            skel.recount()
            if skel.n_leaves == 0:
                return skel
            idx = early_counter[0]
            early_counter[0] += 1
            mname = f'Shard_{chart}_e{idx:04d}'
            nc, nch = core.write_shard_lean(os.path.join(out_dir, f'{mname}.lean'), mname, chart, bx, skel, chunk_size=10)
            all_shards.append((mname, bx, nc, nch))
            return core.BNode('leaf')
        tl = _stitch_and_emit_early(skel.l, core.left_box(bx, skel.ax, skel.mid), chart, tile_top_map, tile_shards_map, out_dir, early_counter, all_shards)
        tr = _stitch_and_emit_early(skel.r, core.right_box(bx, skel.ax, skel.mid), chart, tile_top_map, tile_shards_map, out_dir, early_counter, all_shards)
        return core.BNode('split', ax=skel.ax, mid=skel.mid, l=tl, r=tr)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--chart', required=True, choices=sorted(CHART_CFG.keys()))
    ap.add_argument('--workers', type=int, default=16)
    ap.add_argument('--tile-depth', type=int, default=5)
    ap.add_argument('--u-div', type=int, default=32)
    ap.add_argument('--p-depth', type=int, default=0)
    ap.add_argument('--max-leaves', type=int, default=600)
    ap.add_argument('--out-dir', default=os.path.join(KIT_ROOT, 'shards_v1'))
    args = ap.parse_args()
    os.makedirs(args.out_dir, exist_ok=True)
    chart = args.chart
    axes, sw, _, bw, otag, _, is_ucorner = CHART_CFG[chart]
    root_box = core.ROOT_BOXES[chart]
    t_start = time.time()
    if is_ucorner:
        skel, early_leaves, tiles = build_ucorner_2d_prefilter(chart, root_box, bw, otag, max_u_w=core.S64 // args.u_div, p_split_depth=args.p_depth)
        print(f'[{chart}] 2D u-prefilter (1/{args.u_div}, p_depth={args.p_depth}): {len(early_leaves)} earlyOut leaves + {len(tiles)} live tiles ({time.time() - t_start:.1f}s)', flush=True)
        n_early = len(early_leaves)
    else:
        skel, tiles = build_top_tiles(chart, root_box, axes, sw, args.tile_depth)
        print(f'[{chart}] root split depth={args.tile_depth} -> {len(tiles)} live tiles (workers={args.workers})', flush=True)
        n_early = 0
    tasks = [(chart, tid, bx, args.max_leaves, args.out_dir) for tid, bx in tiles]
    results = {}
    tot_leaves = n_early
    tot_cuts = 0
    tot_open = 0
    tot_ofail = 0
    if args.workers <= 1 or len(tasks) <= 1:
        for tk in tasks:
            r = _solve_one_tile(tk)
            results[r['tid']] = r
            tot_leaves += r['leaves']
            tot_cuts += r['cuts']
            tot_open += r['open']
            tot_ofail += r['ofail']
            print(f"  [{chart}] tile {r['tid']:03d}/{len(tasks)}: leaves={r['leaves']:6,d} cuts={r['cuts']:5,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s)", flush=True)
    else:
        with mp.Pool(processes=min(args.workers, len(tasks))) as pool:
            for r in pool.imap_unordered(_solve_one_tile, tasks):
                results[r['tid']] = r
                tot_leaves += r['leaves']
                tot_cuts += r['cuts']
                tot_open += r['open']
                tot_ofail += r['ofail']
                print(f"  [{chart}] tile {r['tid']:03d}/{len(tasks)}: leaves={r['leaves']:6,d} cuts={r['cuts']:5,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s) | sum_leaves={tot_leaves:,d}", flush=True)
    wall = time.time() - t_start
    print(f'[{chart}] DONE wall={wall:.1f}s open={tot_open} leaves={tot_leaves:,d} cuts={tot_cuts:,d} ofail={tot_ofail:,d}', flush=True)
    if tot_open == 0:
        tile_top_map = {tid: results[tid]['top_node'] for tid in results}
        tile_shards_map = {tid: results[tid]['shards'] for tid in results}
        all_shards = []
        early_counter = [0]
        full_top = _stitch_and_emit_early(skel, root_box, chart, tile_top_map, tile_shards_map, args.out_dir, early_counter, all_shards)
        shard_roots = [s[1] for s in all_shards]
        tname = f'Chart_{chart}_Top'
        core.write_chart_top_lean(os.path.join(args.out_dir, f'{tname}.lean'), tname, chart, full_top, shard_roots)
        summary = dict(chart=chart, open=0, leaves=tot_leaves, cuts=tot_cuts, ofail=tot_ofail, n_shards=len(all_shards), wall_s=round(wall, 2), shards=[dict(mod=s[0], n_certs=s[2], n_chunks=s[3]) for s in all_shards])
        with open(os.path.join(KIT_ROOT, 'summaries', f'summary_{chart}.json'), 'w') as f:
            json.dump(summary, f, indent=2)
        print(f'[{chart}] EMITTED {len(all_shards)} shards + {tname}.lean -> summary_{chart}.json', flush=True)
    else:
        open_tiles = [tid for tid, r in results.items() if r['open'] > 0]
        print(f'[{chart}] WARNING: {len(open_tiles)} open tiles: {open_tiles[:20]}', flush=True)
        sys.exit(2)
if __name__ == '__main__':
    main()
