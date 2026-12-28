import argparse
import json
import math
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
import sheetW_witness_v1 as wit1
import sheetW_witness_v2 as wit
import gen_sheetW_chart_v3 as g3
core.ORACLE_BIN = os.environ.get('SHEETW_ORACLE_BIN', os.path.join(KIT_ROOT, 'oracle', 'sheetW_oracle_v7'))

LINK_MODES = (6, 4, 5)      # the order in which these reasons are tried (make_run.py sets it)

def fast_eval_B7C_v4(lo, hi):
    N = lo.shape[0]
    d = v3.build_u_corner_v3(lo, hi)
    one = d['one']
    zero = v3.tm_const(0.0, N)
    Pic = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rPi = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + v3.R_MUL) + v3.R_TINY
    Pi = v3.tm_var(3, Pic, rPi.astype(complex))
    if d['early_out'].all():
        return d['early_out']
    Pi2 = v3.tm_mul(Pi, Pi)
    Pi3 = v3.tm_mul(Pi2, Pi)
    Pi5 = v3.tm_mul(Pi3, Pi2)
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
    D12p = v3.tm_sub(one, Pi2)
    rqs = v3.tm_add(Pi3, s33W)
    nrqs = v3.tm_neg(rqs)
    rqs_hi = v3.tm_hi(rqs)
    M_lo = v3.tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * (1.0 + v3.R_MUL), 1e+30)
    cand_q0 = ~d['early_out'] & d['ok_base'] & (qsr < 0.55)
    q0_kill = v3._q0_disk_poly_kill_pi(d, Pi, Pi2, Pi3, Pi5, D12p, qsr, cand_q0)
    res = d['early_out'] | q0_kill
    if res.all():
        return res
    Mc = M.c[0]
    rqsc_all = rqs.c[0]
    okM = np.abs(Mc) > 1e-08
    qsc_all = np.where(okM, (rqsc_all / np.where(okM, Mc, 1.0)) ** (1.0 / 3.0), 0.0)
    YQs = np.where(np.abs(qsc_all) > 0.0001, 1.0 / np.where(np.abs(qsc_all) > 0.0001, 3.0 * Mc * qsc_all ** 2, 1.0), 0.0)
    Qs0, okQ = v3.tm_root_quad([nrqs, zero, zero, M], qsc_all, YQs)
    Qs_list = [Qs0, v3.tm_mul_unit(v3.OM1, Qs0), v3.tm_mul_unit(v3.OM2, Qs0)]
    M2hX13 = v3.tm_mul(M2, hX13)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    u3x3 = v3.tm_mul(u3, x3)
    hX12_3_D12p_5 = v3.tm_mul(v3.tm_pow(hX12, 3), v3.tm_pow(D12p, 5))
    K12_fac = v3.tm_mul(v3.tm_mul(rqs, rqs), hX12_3_D12p_5)
    K13_fac = v3.tm_mul(s36W2, v3.tm_pow(hX13, 3))
    W2Pi2 = v3.tm_mul(W2, Pi2)
    r21_q2 = v3.tm_mul(v3.tm_mul(msum, s32W2), D12p)
    x24M2 = v3.tm_mul(x24s38W4M4, M2)
    rqs_lo = v3.tm_lo(rqs)
    rqs_hi2 = v3.tm_hi(rqs)
    h12_lo = v3.tm_lo(hX12)
    h12_hi = v3.tm_hi(hX12)
    d12_lo = v3.tm_lo(D12p)
    d12_hi = v3.tm_hi(D12p)
    s36_lo = v3.tm_lo(s36W2)
    s36_hi = v3.tm_hi(s36W2)
    h13_lo = v3.tm_lo(hX13)
    h13_hi = v3.tm_hi(hX13)
    h23_lo = v3.tm_lo(hX23)
    h23_hi = v3.tm_hi(hX23)
    x24M2_lo = v3.tm_lo(x24M2)
    x24M2_hi = v3.tm_hi(x24M2)
    x24_lo = v3.tm_lo(x24s38W4M4)
    x24_hi = v3.tm_hi(x24s38W4M4)
    pi_lo = v3.tm_lo(Pi)
    pi_hi = v3.tm_hi(Pi)
    all_ok = d['ok_base'] & okQ & okM
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = v3.tm_mul(Qs, Qs)
        Qs3 = v3.tm_mul(Qs2, Qs)
        D13p = v3.tm_sub(Qs2, Pi2)
        D23p = v3.tm_sub(Qs2, one)
        r21_p = v3.tm_mul(r21_q2, Qs2)
        r22p_p = v3.tm_mul(v3.tm_mul(msum, M2), D13p)
        r23_q2 = v3.tm_add(v3.tm_sub(v3.tm_mul(one_p_s32, Pi), u3x3), v3.tm_mul(v3.tm_mul(a23, M3), Qs))
        r23_p = v3.tm_mul(Qs2, r23_q2)
        r2b_p = v3.tm_add(v3.tm_mul(v3.tm_mul(x3, D12p), Qs2), D13p)
        m12_p = v3.tm_sub(v3.tm_mul(hX12, r22p_p), v3.tm_mul(hX13, r21_p))
        m13_p = v3.tm_sub(v3.tm_mul(hX12, r23_p), v3.tm_mul(v3.tm_mul(x22s34, Pi), r21_p))
        m23p_p = v3.tm_sub(v3.tm_mul(hX13, r23_p), v3.tm_mul(v3.tm_mul(x22s34, Pi), r22p_p))
        m1b_p = v3.tm_sub(v3.tm_mul(hX12, r2b_p), v3.tm_mul(x22s34, r21_p))
        m2b_p = v3.tm_sub(v3.tm_mul(hX13, r2b_p), v3.tm_mul(x22s34, r22p_p))
        m3b_p = v3.tm_sub(v3.tm_mul(Pi, r2b_p), r23_p)
        c13_p = v3.tm_mul(v3.tm_sub(v3.tm_mul(rqs, Qs2), Pi5), M2hX13)
        t33_p = v3.tm_mul(M2, v3.tm_sub(v3.tm_mul(rqs, D23p), u3))
        Q12_pi = v3.tm_sub(v3.tm_add(v3.tm_sub(v3.tm_mul(M2hX13, v3.tm_mul(v3.tm_add(v3.tm_mul(v3.tm_mul(s33W, Pi3), D23p), v3.tm_mul(v3.tm_mul(u3, Pi), D13p)), r2b_p)), v3.tm_mul(v3.tm_mul(M2, Pi3), v3.tm_mul(D13p, m23p_p))), v3.tm_mul(v3.tm_mul(x22s34, Pi), v3.tm_mul(v3.tm_mul(t33_p, D13p), r22p_p))), v3.tm_mul(v3.tm_mul(c13_p, D23p), r23_p))
        r31_p = v3.tm_add(v3.tm_neg(v3.tm_mul(v3.tm_mul(W2hX12, rqs), D23p)), v3.tm_mul(v3.tm_mul(x22s34, G1), v3.tm_mul(Pi3, D12p)))
        Q13_pi = v3.tm_sub(v3.tm_add(v3.tm_mul(v3.tm_mul(v3.tm_mul(Pi, t33_p), D12p), m1b_p), v3.tm_mul(v3.tm_mul(M2, v3.tm_mul(Pi3, D12p)), m13_p)), v3.tm_mul(r31_p, m3b_p))
        MQsD13 = v3.tm_mul(M, v3.tm_mul(Qs, D13p))
        cTM_q2 = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, Pi), v3.tm_mul(v3.tm_mul(M2, D12p), v3.tm_mul(MQsD13, r22p_p))), v3.tm_mul(v3.tm_mul(c13_p, D12p), r23_q2))
        W2hX12MQsD13 = v3.tm_mul(W2hX12, MQsD13)
        pM_q2 = v3.tm_add(v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12MQsD13, v3.tm_mul(Pi2, m23p_p))), v3.tm_mul(v3.tm_mul(x22s34, v3.tm_mul(M2hX13, s33W)), v3.tm_mul(v3.tm_mul(D12p, Pi5), r21_q2))), v3.tm_add(v3.tm_mul(hX12, v3.tm_mul(Pi2, cTM_q2)), v3.tm_mul(u3, v3.tm_sub(v3.tm_add(v3.tm_mul(W2hX12MQsD13, m2b_p), v3.tm_mul(v3.tm_mul(v3.tm_mul(M, Qs3), M2hX13), v3.tm_mul(v3.tm_mul(hX12, D12p), r2b_p))), v3.tm_mul(v3.tm_mul(c13_p, D12p), v3.tm_mul(x22s34, r21_q2))))))
        P23_q2 = v3.tm_add(v3.tm_mul(M2, pM_q2), v3.tm_mul(v3.tm_mul(G1, v3.tm_mul(x22s34, Pi2)), cTM_q2))
        Q12_sq = v3.tm_mul(Q12_pi, Q12_pi)
        D13p5 = v3.tm_pow(D13p, 5)
        D23p5 = v3.tm_pow(D23p, 5)
        K12_13 = v3.tm_mul(K12_fac, Q12_sq)
        K13_13 = v3.tm_mul(K13_fac, v3.tm_mul(D13p5, v3.tm_mul(Q13_pi, Q13_pi)))
        K12_q4 = v3.tm_mul(v3.tm_mul(x24M2, Qs2), v3.tm_mul(hX12_3_D12p_5, Q12_sq))
        K23_q4 = v3.tm_mul(v3.tm_mul(Pi2, v3.tm_mul(hX23, D23p5)), v3.tm_mul(P23_q2, P23_q2))
        K13_23 = v3.tm_mul(x24s38W4M4, K13_13)
        Qs4 = v3.tm_mul(Qs2, Qs2)
        K23_full = v3.tm_mul(Qs4, K23_q4)
        q12_lo, q12_hi = (v3.tm_lo(Q12_pi), v3.tm_hi(Q12_pi))
        q13_lo, q13_hi = (v3.tm_lo(Q13_pi), v3.tm_hi(Q13_pi))
        d13_lo, d13_hi = (v3.tm_lo(D13p), v3.tm_hi(D13p))
        d23_lo, d23_hi = (v3.tm_lo(D23p), v3.tm_hi(D23p))
        p23_lo, p23_hi = (v3.tm_lo(P23_q2), v3.tm_hi(P23_q2))
        qs_lo, qs_hi = (v3.tm_lo(Qs), v3.tm_hi(Qs))
        k12_lo = rqs_lo ** 2 * h12_lo ** 3 * d12_lo ** 5 * q12_lo ** 2
        k12_hi = rqs_hi2 ** 2 * h12_hi ** 3 * d12_hi ** 5 * q12_hi ** 2
        k13_lo = s36_lo * h13_lo ** 3 * d13_lo ** 5 * q13_lo ** 2
        k13_hi = s36_hi * h13_hi ** 3 * d13_hi ** 5 * q13_hi ** 2
        k12q4_lo = x24M2_lo * qs_lo ** 2 * h12_lo ** 3 * d12_lo ** 5 * q12_lo ** 2
        k12q4_hi = x24M2_hi * qs_hi ** 2 * h12_hi ** 3 * d12_hi ** 5 * q12_hi ** 2
        k23q4_lo = pi_lo ** 2 * h23_lo * d23_lo ** 5 * p23_lo ** 2
        k23q4_hi = pi_hi ** 2 * h23_hi * d23_hi ** 5 * p23_hi ** 2
        k1323_lo = x24_lo * k13_lo
        k1323_hi = x24_hi * k13_hi
        k23f_lo = qs_lo ** 4 * k23q4_lo
        k23f_hi = qs_hi ** 4 * k23q4_hi
        k_mod = (k12_lo > k13_hi) | (k13_lo > k12_hi) | (k12q4_lo > k23q4_hi) | (k23q4_lo > k12q4_hi) | (k1323_lo > k23f_hi) | (k23f_lo > k1323_hi)
        W2hX12rqsD13 = v3.tm_mul(v3.tm_mul(W2hX12, rqs), D13p)
        D12pD13p = v3.tm_mul(D12p, D13p)
        x22Pi3D12D13 = v3.tm_mul(v3.tm_mul(x22s34, Pi3), D12pD13p)
        T_num_pi = v3.tm_sub(v3.tm_sub(v3.tm_mul(v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12rqsD13, D23p)), v3.tm_mul(G1, x22Pi3D12D13)), m2b_p), v3.tm_mul(v3.tm_mul(c13_p, v3.tm_mul(D12p, D23p)), m1b_p)), v3.tm_mul(v3.tm_mul(M2, x22Pi3D12D13), m12_p))
        A_m1 = v3.tm_mul(hX12_3_D12p_5, Q12_sq)
        B_m1 = v3.tm_mul(W2Pi2, v3.tm_mul(T_num_pi, T_num_pi))
        prod = A_m1.c[0] * np.conj(B_m1.c[0])
        eA = np.sum(v3.lean_cAbsHi(A_m1.c[1:]), axis=0) + A_m1.rem
        eB = np.sum(v3.lean_cAbsHi(B_m1.c[1:]), axis=0) + B_m1.rem
        mrad = np.abs(A_m1.c[0]) * eB + np.abs(B_m1.c[0]) * eA + eA * eB
        k_m1 = (prod.real + mrad * 1.01 < 0.0) | (np.abs(prod.imag) > mrad * 1.01)
        k_b = k_mod | v3.tm_nz(v3.tm_sub(K12_13, K13_13)) | v3.tm_nz(v3.tm_sub(K12_q4, K23_q4)) | v3.tm_nz(v3.tm_sub(K13_23, K23_full)) | k_m1
        all_ok = all_ok & k_b
    return res | all_ok

def build_wit_B7BULK_qmode2(boxes):
    N = len(boxes)
    geoms = [core.box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    xirc = np.array([(g[4] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    xiic = np.array([(g[5] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    xirad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    Xi = v3.tm_var(3, xirc + 1j * xiic, xirad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (_, _, _, s3_3, _, _, _) = wit1._solve_W_wit(x2, s3, x2c, s3c)
    s33W = v3.tm_mul(s3_3, W)
    M = v3.tm_add(one, s33W)
    s3Xi = v3.tm_mul(s3, Xi)
    P_fb, yp_fb, okP_fb = wit1._tm_inv_wit(s3Xi)
    rq_fb = v3.tm_add(one, v3.tm_mul(s33W, v3.tm_pow(P_fb, 3)))
    Q0_fb, yq_fb, okQ_fb = wit1._solve_Q0_wit(M, rq_fb)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okP_fb[i] and okQ_fb[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = core.pack_poly(W.c[:, i])
        pre, pim = core.pack_poly(P_fb.c[:, i])
        qre, qim = core.pack_poly(Q0_fb.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirm=g[4], xiim=g[5], xirad=g[6], wre=wre, wim=wim, ywr=core.pack_s(yw[i].real), ywi=core.pack_s(yw[i].imag), qmode=2, qsrad=0, qre=qre, qim=qim, yqr=core.pack_s(yq_fb[i].real), yqi=core.pack_s(yq_fb[i].imag), m0=7, m1=7, m2=7, pre=pre, pim=pim, ypr=core.pack_s(yp_fb[i].real), ypi=core.pack_s(yp_fb[i].imag), trad=0)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'xirm', 'xiim', 'xirad', 'wre', 'wim', 'ywr', 'ywi', 'qmode', 'qsrad', 'qre', 'qim', 'yqr', 'yqi', 'm0', 'm1', 'm2', 'pre', 'pim', 'ypr', 'ypi', 'trad']]
        qlines.append('B7BULK_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def run_b7bulk_tile_bfs(bx, sw, max_depth=100, max_open=400000):
    root_node = core.BNode('cut', tag=0)
    frontier = [(bx, root_node)]
    n_leaves = 0
    n_cuts = 0
    n_ofail = 0
    w_arr = np.array(sw, dtype=np.float64)
    for depth in range(max_depth + 1):
        if not frontier:
            break
        rem = []
        cut_lines = []
        cut_cands = []
        for b0, nd in frontier:
            ct = core.find_cut_tag('B7BULK', b0)
            if ct is not None:
                cut_lines.append(f'CUT B7BULK {ct} ' + ' '.join((str(v) for v in b0)))
                cut_cands.append((b0, nd, ct))
            else:
                rem.append((b0, nd))
        if cut_lines:
            res_c = core.call_oracle(cut_lines, max_workers=1)
            for (b0, nd, ct), r in zip(cut_cands, res_c):
                if r == '1':
                    nd.kind = 'cut'
                    nd.tag = ct
                    n_cuts += 1
                else:
                    rem.append((b0, nd))
        if not rem:
            frontier = []
            break
        lo = np.array([[b0[0] / core.S64, b0[2] / core.S64, b0[4] / core.S64, b0[6] / core.S64] for b0, _ in rem], dtype=np.float64)
        hi = np.array([[b0[1] / core.S64, b0[3] / core.S64, b0[5] / core.S64, b0[7] / core.S64] for b0, _ in rem], dtype=np.float64)
        cand_mask = wit.fast_eval_B7BULK_v2(lo, hi)
        next_open = [rem[i] for i in np.nonzero(~cand_mask)[0].tolist()]
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = wit.build_wit_B7BULK_v2(cand_boxes)
            valid_pos = [j for j, q in enumerate(qlines) if q is not None]
            failed_for_fb = [j for j, q in enumerate(qlines) if q is None]
            if valid_pos:
                ores = core.call_oracle([qlines[j] for j in valid_pos], max_workers=1)
                for j, r in zip(valid_pos, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        nd.kind = 'leaf'
                        nd.cert = core.apply_oracle_modes('B7BULK_AUTO', certs[j], [int(x) for x in parts[1:]])
                        n_leaves += 1
                    else:
                        failed_for_fb.append(j)
            if failed_for_fb:
                fb_boxes = [rem[cand_idx[j]][0] for j in failed_for_fb]
                fb_certs, fb_qlines = build_wit_B7BULK_qmode2(fb_boxes)
                fb_valid = [k for k, q in enumerate(fb_qlines) if q is not None]
                fb_bad = set((k for k, q in enumerate(fb_qlines) if q is None))
                if fb_valid:
                    fb_ores = core.call_oracle([fb_qlines[k] for k in fb_valid], max_workers=1)
                    for k, r in zip(fb_valid, fb_ores):
                        j = failed_for_fb[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = core.apply_oracle_modes('B7BULK_AUTO', fb_certs[k], [int(x) for x in parts[1:]])
                            n_leaves += 1
                        else:
                            fb_bad.add(k)
                for k in sorted(fb_bad):
                    next_open.append(rem[cand_idx[failed_for_fb[k]]])
                    n_ofail += 1
        if not next_open:
            frontier = []
            break
        if depth == max_depth or len(next_open) > max_open:
            return (root_node, len(next_open), n_leaves, n_cuts, n_ofail)
        new_f = []
        for b0, nd in next_open:
            best_ax = 0
            best_sc = -1.0
            for ax in (0, 1, 2, 3):
                span = b0[2 * ax + 1] - b0[2 * ax]
                if span >= 2:
                    sc = float(span) * w_arr[ax]
                    if sc > best_sc:
                        best_sc = sc
                        best_ax = ax
            mid = (b0[2 * best_ax] + b0[2 * best_ax + 1]) // 2
            ln = core.BNode('cut', tag=0)
            rn = core.BNode('cut', tag=0)
            nd.kind = 'split'
            nd.ax = best_ax
            nd.mid = mid
            nd.l = ln
            nd.r = rn
            new_f.append((core.left_box(b0, best_ax, mid), ln))
            new_f.append((core.right_box(b0, best_ax, mid), rn))
        frontier = new_f
    root_node.recount()
    return (root_node, len(frontier), n_leaves, n_cuts, n_ofail)

def build_wit_B4P1_OUT_mode45(boxes, mode=4):
    N = len(boxes)
    geoms, base_certs, udata = wit1._build_ucorner_base_wits(boxes)
    eprc = np.array([(g[4] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    epic = np.array([(g[5] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    eprad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    ep = v3.tm_var(3, eprc + 1j * epic, eprad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    two = v3.tm_const(2.0, N)
    three = v3.tm_const(3.0, N)
    P = v3.tm_add(one, ep)
    P2 = v3.tm_mul(P, P)
    P3 = v3.tm_mul(P2, P)
    ep2 = v3.tm_mul(ep, ep)
    ep3 = v3.tm_mul(ep2, ep)
    D12_e = v3.tm_add(two, ep)
    P3m1_e = v3.tm_add(three, v3.tm_mul(ep, v3.tm_add(three, ep)))
    s33W = udata['s33W']
    M = udata['M']
    rq = v3.tm_add(one, v3.tm_mul(s33W, P3))
    dQ, yd, okD = wit1._solve_dQ_wit(M, s33W, P3m1_e, ep, ep2)
    Q0 = v3.tm_add(one, v3.tm_mul(ep, dQ))
    D13_e = v3.tm_mul(dQ, v3.tm_add(Q0, one))
    D23_e = v3.tm_sub(D13_e, D12_e)
    u = udata['u']
    u2 = udata['u2']
    u3 = v3.tm_mul(u2, u)
    x2 = udata['x2']
    x3 = udata['x3']
    mu3 = udata['mu3']
    inv_mu3 = udata['inv_mu3']
    M2 = v3.tm_mul(M, M)
    W2 = v3.tm_mul(v3.tm_mul(u2, x2), v3.tm_mul(mu3, v3.tm_mul(mu3, mu3)))
    s32W2 = v3.tm_mul(x3, W2)
    x2s32 = inv_mu3
    x22s34 = v3.tm_mul(inv_mu3, inv_mu3)
    hX12 = v3.tm_sub(u2, one)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    hX23 = v3.tm_sub(M2, s32W2)
    one_p_s32 = v3.tm_add(one, x3)
    msum = v3.tm_add(x2s32, one_p_s32)
    M2hX13 = v3.tm_mul(M2, hX13)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    C12_p = v3.tm_neg(v3.tm_mul(W2hX12, rq))
    C12 = v3.tm_mul(C12_p, P2)
    Q2 = v3.tm_mul(Q0, Q0)
    r21_e = v3.tm_mul(v3.tm_mul(msum, s32W2), v3.tm_mul(D12_e, Q2))
    r22p_e = v3.tm_mul(v3.tm_mul(msum, M2), D13_e)
    r22_e = v3.tm_mul(P2, r22p_e)
    r2b_e = v3.tm_add(v3.tm_mul(v3.tm_mul(x3, D12_e), Q2), v3.tm_mul(P2, D13_e))
    c13_d12 = v3.tm_mul(v3.tm_sub(v3.tm_mul(rq, Q2), one), M2hX13)
    r31_d13_e = v3.tm_add(v3.tm_mul(C12, D23_e), v3.tm_mul(v3.tm_mul(x22s34, G1), v3.tm_mul(P2, D12_e)))
    e1_e2 = v3.tm_mul(r31_d13_e, D13_e)
    e2_e2 = v3.tm_mul(c13_d12, v3.tm_mul(D12_e, D23_e))
    b3_e2 = v3.tm_neg(v3.tm_mul(v3.tm_mul(x22s34, P2), v3.tm_mul(v3.tm_mul(D12_e, D13_e), M2)))
    T_num_e3 = v3.tm_add(v3.tm_sub(v3.tm_mul(hX12, v3.tm_sub(v3.tm_mul(r22_e, b3_e2), v3.tm_mul(r2b_e, e2_e2))), v3.tm_mul(hX13, v3.tm_sub(v3.tm_mul(r21_e, b3_e2), v3.tm_mul(r2b_e, e1_e2)))), v3.tm_mul(x22s34, v3.tm_sub(v3.tm_mul(r21_e, e2_e2), v3.tm_mul(r22_e, e1_e2))))
    re_, yre, okre = wit1._tm_sqrt_wit(ep3)
    if mode == 4:
        rsq, yrsq, okr = wit1._tm_sqrt_wit(v3.tm_mul(hX13, D13_e))
        invD, yiD, oki = wit1._tm_inv_wit(v3.tm_mul(rq, T_num_e3))
    elif mode == 5:
        rsq, yrsq, okr = wit1._tm_sqrt_wit(v3.tm_mul(hX12, D12_e))
        invD, yiD, oki = wit1._tm_inv_wit(v3.tm_mul(v3.tm_mul(s33W, P), T_num_e3))
    else:
        Sx = v3.tm_mul(x22s34, v3.tm_mul(W2, M2))
        rsq, yrsq, okr = wit1._tm_sqrt_wit(v3.tm_mul(hX23, D23_e))
        invD, yiD, oki = wit1._tm_inv_wit(v3.tm_mul(v3.tm_mul(Sx, v3.tm_mul(s33W, P)), v3.tm_mul(rq, T_num_e3)))
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not (udata['ok_all'][i] and okD[i] and okre[i] and okr[i] and oki[i]):
            certs.append(None)
            qlines.append(None)
            continue
        dre, dim = core.pack_poly(dQ.c[:, i])
        rere, reim = core.pack_poly(re_.c[:, i])
        rre, rim = core.pack_poly(rsq.c[:, i])
        ire, iim = core.pack_poly(invD.c[:, i])
        b0 = wit1._zero_b4p1_b0()
        b0['mode'] = mode
        b0['rere'], b0['reim'], b0['reyr'], b0['reyi'] = (rere, reim, core.pack_s(yre[i].real), core.pack_s(yre[i].imag))
        b0['invre'], b0['invim'], b0['invyr'], b0['invyi'] = (ire, iim, core.pack_s(yiD[i].real), core.pack_s(yiD[i].imag))
        if mode == 4:
            b0['r13re'], b0['r13im'], b0['r13yr'], b0['r13yi'] = (rre, rim, core.pack_s(yrsq[i].real), core.pack_s(yrsq[i].imag))
        elif mode == 5:
            b0['r12re'], b0['r12im'], b0['r12yr'], b0['r12yi'] = (rre, rim, core.pack_s(yrsq[i].real), core.pack_s(yrsq[i].imag))
        else:
            b0['r23re'], b0['r23im'], b0['r23yr'], b0['r23yi'] = (rre, rim, core.pack_s(yrsq[i].real), core.pack_s(yrsq[i].imag))
        c = dict(base=ub, eprm=g[4], epim=g[5], eprad=g[6], dre=dre, dim=dim, ydr=core.pack_s(yd[i].real), ydi=core.pack_s(yd[i].imag), b0=b0, m1=0, m2=0, trad=0)
        certs.append(c)
        vals = wit1._ubase_fields(ub) + [c['eprm'], c['epim'], c['eprad'], c['dre'], c['dim'], c['ydr'], c['ydi']] + wit1._b4p1_b0_fields(b0) + [0, 0, 0]
        qlines.append('B4P1_OUT_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def run_b4p1_out_tile_bfs(bx, max_depth=90, max_open=400000):
    root_node = core.BNode('cut', tag=0)
    frontier = [(bx, root_node)]
    n_leaves = 0
    n_cuts = 0
    n_ofail = 0
    for depth in range(max_depth + 1):
        if not frontier:
            break
        rem = []
        cut_lines = []
        cut_cands = []
        for b0, nd in frontier:
            ct = core.find_cut_tag('B4P1_OUT', b0)
            if ct is not None:
                cut_lines.append(f'CUT B4P1_OUT {ct} ' + ' '.join((str(v) for v in b0)))
                cut_cands.append((b0, nd, ct))
            else:
                rem.append((b0, nd))
        if cut_lines:
            res_c = core.call_oracle(cut_lines, max_workers=1)
            for (b0, nd, ct), r in zip(cut_cands, res_c):
                if r == '1':
                    nd.kind = 'cut'
                    nd.tag = ct
                    n_cuts += 1
                else:
                    rem.append((b0, nd))
        if not rem:
            frontier = []
            break
        lo = np.array([[b0[0] / core.S64, b0[2] / core.S64, b0[4] / core.S64, b0[6] / core.S64] for b0, _ in rem], dtype=np.float64)
        hi = np.array([[b0[1] / core.S64, b0[3] / core.S64, b0[5] / core.S64, b0[7] / core.S64] for b0, _ in rem], dtype=np.float64)
        cand_mask = g3.fast_eval_B4P1_OUT_v3(lo, hi)
        next_open = [rem[i] for i in np.nonzero(~cand_mask)[0].tolist()]
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = wit.build_wit_B4P1_OUT(cand_boxes)
            vp = [j for j, q in enumerate(qlines) if q is not None]
            failed_js = [j for j, q in enumerate(qlines) if q is None]
            if vp:
                ores = core.call_oracle([qlines[j] for j in vp], max_workers=1)
                for j, r in zip(vp, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        nd.kind = 'leaf'
                        nd.cert = core.apply_oracle_modes('B4P1_OUT_AUTO', certs[j], [int(x) for x in parts[1:]])
                        n_leaves += 1
                    else:
                        failed_js.append(j)
            small_failed = [j for j in failed_js if max((rem[cand_idx[j]][0][2 * k + 1] - rem[cand_idx[j]][0][2 * k] for k in range(4))) <= core.S64 // 128]
            wide_failed = [j for j in failed_js if max((rem[cand_idx[j]][0][2 * k + 1] - rem[cand_idx[j]][0][2 * k] for k in range(4))) > core.S64 // 128]
            failed_js = small_failed
            for try_mode in LINK_MODES:
                if not failed_js:
                    break
                fb_boxes = [rem[cand_idx[j]][0] for j in failed_js]
                fb_certs, fb_qs = build_wit_B4P1_OUT_mode45(fb_boxes, mode=try_mode)
                fvp = [k for k, q in enumerate(fb_qs) if q is not None]
                still_bad = set((k for k, q in enumerate(fb_qs) if q is None))
                if fvp:
                    fores = core.call_oracle([fb_qs[k] for k in fvp], max_workers=1)
                    for k, r in zip(fvp, fores):
                        j = failed_js[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = core.apply_oracle_modes('B4P1_OUT_AUTO', fb_certs[k], [int(x) for x in parts[1:]])
                            n_leaves += 1
                        else:
                            still_bad.add(k)
                failed_js = [failed_js[k] for k in sorted(still_bad)]
            for j in wide_failed + failed_js:
                next_open.append(rem[cand_idx[j]])
                n_ofail += 1
        if not next_open:
            frontier = []
            break
        if depth == max_depth or len(next_open) > max_open:
            return (root_node, len(next_open), n_leaves, n_cuts, n_ofail)
        new_f = []
        for b0, nd in next_open:
            best_ax = max(range(4), key=lambda ax: b0[2 * ax + 1] - b0[2 * ax])
            mid = (b0[2 * best_ax] + b0[2 * best_ax + 1]) // 2
            ln = core.BNode('cut', tag=0)
            rn = core.BNode('cut', tag=0)
            nd.kind = 'split'
            nd.ax = best_ax
            nd.mid = mid
            nd.l = ln
            nd.r = rn
            new_f.append((core.left_box(b0, best_ax, mid), ln))
            new_f.append((core.right_box(b0, best_ax, mid), rn))
        frontier = new_f
    root_node.recount()
    return (root_node, len(frontier), n_leaves, n_cuts, n_ofail)

def _solve_one_tile_v4(args):
    chart, tid, bx, max_leaves_per_shard, out_dir = args
    orig_call = core.call_oracle
    core.call_oracle = lambda lines, max_workers=1: orig_call(lines, max_workers=1)
    t0 = time.time()
    if chart == 'B7BULK':
        tree, nopen, nleaves, ncuts, nofail = run_b7bulk_tile_bfs(bx, (0.5, 2.0, 2.0, 2.0), max_depth=105)
    elif chart == 'B4P1_OUT':
        tree, nopen, nleaves, ncuts, nofail = run_b4p1_out_tile_bfs(bx, max_depth=90)
    elif chart == 'B7C':
        tree, nopen, nleaves, ncuts, nofail = core.run_exact_btree_bfs('B7C', bx, [0, 1, 2, 3], (1.0, 1.0, 1.0, 1.0), fast_eval_B7C_v4, wit.build_wit_B7C_v2, 'B7C_AUTO', max_depth=120, max_open=400000, verbose=True)
    else:
        axes, sw, fe, bw, otag, md, _ = g3.CHART_CFG[chart]
        tree, nopen, nleaves, ncuts, nofail = core.run_exact_btree_bfs(chart, bx, axes, sw, fe, bw, otag, max_depth=md, max_open=400000, verbose=True)
    dt = time.time() - t0
    if nopen > 0:
        return dict(tid=tid, open=nopen, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=[], top_node=None)
    tile_top, shards = core.split_tree_into_shards(tree, bx, max_leaves=max_leaves_per_shard)
    shard_recs = []
    for si, (sbx, snd) in enumerate(shards):
        mname = f'Shard_{chart}_t{tid:04d}_{si:03d}'
        nc, nch = core.write_shard_lean(os.path.join(out_dir, f'{mname}.lean'), mname, chart, sbx, snd, chunk_size=10)
        shard_recs.append((mname, sbx, nc, nch))
    return dict(tid=tid, open=0, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=shard_recs, top_node=tile_top)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--chart', required=True, choices=sorted(g3.CHART_CFG.keys()))
    ap.add_argument('--workers', type=int, default=16)
    ap.add_argument('--tile-depth', type=int, default=7)
    ap.add_argument('--u-div', type=int, default=32)
    ap.add_argument('--p-depth', type=int, default=2)
    ap.add_argument('--max-leaves', type=int, default=600)
    ap.add_argument('--out-dir', default=os.path.join(KIT_ROOT, 'shards_v1'))
    args = ap.parse_args()
    os.makedirs(args.out_dir, exist_ok=True)
    chart = args.chart
    axes, sw, _, bw, otag, _, is_ucorner = g3.CHART_CFG[chart]
    root_box = core.ROOT_BOXES[chart]
    t_start = time.time()
    if is_ucorner:
        skel, early_leaves, tiles = g3.build_ucorner_2d_prefilter(chart, root_box, bw, otag, max_u_w=core.S64 // args.u_div, p_split_depth=args.p_depth)
        print(f'[{chart}] 2D u-prefilter (1/{args.u_div}, p_depth={args.p_depth}): {len(early_leaves)} earlyOut leaves + {len(tiles)} live tiles ({time.time() - t_start:.1f}s)', flush=True)
        n_early = len(early_leaves)
    else:
        skel, tiles = g3.build_top_tiles(chart, root_box, axes, sw, args.tile_depth)
        print(f'[{chart}] root split depth={args.tile_depth} -> {len(tiles)} live tiles (workers={args.workers})', flush=True)
        n_early = 0
    tasks = [(chart, tid, bx, args.max_leaves, args.out_dir) for tid, bx in tiles]
    results = {}
    tot_leaves = n_early
    tot_cuts = 0
    tot_open = 0
    tot_ofail = 0
    done_cnt = 0
    with mp.Pool(processes=min(args.workers, max(1, len(tasks)))) as pool:
        for r in pool.imap_unordered(_solve_one_tile_v4, tasks):
            done_cnt += 1
            results[r['tid']] = r
            tot_leaves += r['leaves']
            tot_cuts += r['cuts']
            tot_open += r['open']
            tot_ofail += r['ofail']
            if done_cnt <= 20 or done_cnt % 20 == 0 or r['open'] > 0 or (done_cnt == len(tasks)):
                print(f"  [{chart}] {done_cnt:4d}/{len(tasks)} (t{r['tid']:04d}): leaves={r['leaves']:6,d} cuts={r['cuts']:5,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s) | sum_leaves={tot_leaves:,d}", flush=True)
    wall = time.time() - t_start
    print(f'[{chart}] DONE wall={wall:.1f}s open={tot_open} leaves={tot_leaves:,d} cuts={tot_cuts:,d} ofail={tot_ofail:,d}', flush=True)
    if tot_open == 0:
        tile_top_map = {tid: results[tid]['top_node'] for tid in results}
        tile_shards_map = {tid: results[tid]['shards'] for tid in results}
        all_shards = []
        early_counter = [0]
        full_top = g3._stitch_and_emit_early(skel, root_box, chart, tile_top_map, tile_shards_map, args.out_dir, early_counter, all_shards)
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
