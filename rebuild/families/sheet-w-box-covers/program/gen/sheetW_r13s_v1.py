import numpy as np
import sheetW_btree_core_v1 as core
import run_sheetW_bf2_complete_v3 as v3
import sheetW_witness_v1 as wit1
import sheetW_witness_v2 as wit2
import gen_sheetW_chart_v4 as g4
ZERO_PACK = wit1.ZERO_PACK
B = core.B

def _zero_r13s_branch():
    return dict(mode=0, trad=0, isre=ZERO_PACK, isim=ZERO_PACK, isyr=B, isyi=B, sdre=ZERO_PACK, sdim=ZERO_PACK, sdyr=B, sdyi=B, ipre=ZERO_PACK, ipim=ZERO_PACK, ipyr=B, ipyi=B, k1=0, k2=0)

def _r13s_branch_fields(w):
    return [w['mode'], w['trad'], w['isre'], w['isim'], w['isyr'], w['isyi'], w['sdre'], w['sdim'], w['sdyr'], w['sdyi'], w['ipre'], w['ipim'], w['ipyr'], w['ipyi'], w['k1'], w['k2']]

def _fmt_r13s_branch(w):
    return f"{{ mode := {w['mode']}, trad := {w['trad']}, isre := {w['isre']}, isim := {w['isim']}, isyr := {w['isyr']}, isyi := {w['isyi']}, sdre := {w['sdre']}, sdim := {w['sdim']}, sdyr := {w['sdyr']}, sdyi := {w['sdyi']}, ipre := {w['ipre']}, ipim := {w['ipim']}, ipyr := {w['ipyr']}, ipyi := {w['ipyi']}, k1 := {w['k1']}, k2 := {w['k2']} }}"

def _build_r13s_3branches(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, D12, rq, C12, M2hX13, M2rq, P2M2p3, Q0):
    N = Q0.c.shape[1]
    one = v3.tm_const(1.0, N)
    Q_list = [Q0, v3.tm_mul_unit(v3.OM1, Q0), v3.tm_mul_unit(v3.OM2, Q0)]
    hX12_3 = v3.tm_pow(hX12, 3)
    D12_3 = v3.tm_pow(D12, 3)
    hX13_3 = v3.tm_pow(hX13, 3)
    hX12_3_D12_3 = v3.tm_mul(hX12_3, D12_3)
    hX13_sq = v3.tm_mul(hX13, hX13)
    s36W2_P6 = v3.tm_mul(s36W2, P6)
    W4_M4 = v3.tm_mul(W4, M4)
    x22_P2 = v3.tm_mul(x22s34, P2)
    out_per_branch = []
    for Q in Q_list:
        Q2 = v3.tm_mul(Q, Q)
        Q6 = v3.tm_pow(Q2, 3)
        D13 = v3.tm_sub(Q2, one)
        D23 = v3.tm_sub(Q2, P2)
        c13_d12 = v3.tm_mul(v3.tm_sub(v3.tm_mul(rq, Q2), one), M2hX13)
        t33 = v3.tm_sub(v3.tm_mul(M2rq, D23), P2M2p3)
        D13_D23 = v3.tm_mul(D13, D23)
        D12_D23 = v3.tm_mul(D12, D23)
        D12_D13 = v3.tm_mul(D12, D13)
        c12 = v3.tm_mul(C12, D13_D23)
        c13 = v3.tm_mul(c13_d12, D12_D23)
        c23 = v3.tm_mul(x22_P2, D12_D13)
        e1 = v3.tm_add(c12, v3.tm_mul(c23, G1))
        e2 = c13
        e3 = v3.tm_mul(v3.tm_mul(x22s34, t33), D12_D13)
        b3 = v3.tm_neg(v3.tm_mul(c23, M2))
        coeff_V = v3.tm_sub(v3.tm_mul(e1, hX13), v3.tm_mul(e2, hX12))
        coeff_S = v3.tm_sub(v3.tm_mul(e2, x22s34), v3.tm_mul(b3, hX13))
        rhs_S = v3.tm_sub(v3.tm_mul(e2, x22s34), v3.tm_mul(e3, hX13))
        inv_cS, y_cS, ok_cS = wit1._tm_inv_wit(coeff_S)
        s0 = v3.tm_mul(rhs_S, inv_cS)
        s1 = v3.tm_neg(v3.tm_mul(coeff_V, inv_cS))
        v13_0 = v3.tm_mul(x22s34, v3.tm_sub(s0, one))
        v13_1 = v3.tm_sub(v3.tm_mul(x22s34, s1), hX12)
        A12 = v3.tm_mul(v3.tm_mul(M2, Q6), hX12_3_D12_3)
        A13 = v3.tm_mul(s36W2_P6, v3.tm_mul(hX13_3, v3.tm_pow(D13, 3)))
        p1 = v3.tm_sub(v3.tm_mul(A12, hX13_sq), v3.tm_mul(A13, v3.tm_mul(v13_1, v13_1)))
        q1 = v3.tm_neg(v3.tm_sc(v3.tm_mul(A13, v3.tm_mul(v13_0, v13_1)), 2.0))
        r1 = v3.tm_neg(v3.tm_mul(A13, v3.tm_mul(v13_0, v13_0)))
        disc = v3.tm_sub(v3.tm_mul(q1, q1), v3.tm_sc(v3.tm_mul(p1, r1), 4.0))
        sd, y_sd, ok_sd = wit1._tm_sqrt_wit(disc)
        ip, y_ip, ok_ip = wit1._tm_inv_wit(v3.tm_sc(p1, 2.0))
        b_dicts = []
        for i in range(N):
            w = _zero_r13s_branch()
            if ok_cS[i]:
                isre, isim = core.pack_poly(inv_cS.c[:, i])
                w['isre'], w['isim'] = (isre, isim)
                w['isyr'], w['isyi'] = (core.pack_s(y_cS[i].real), core.pack_s(y_cS[i].imag))
                if ok_sd[i] and ok_ip[i]:
                    sdre, sdim = core.pack_poly(sd.c[:, i])
                    ipre, ipim = core.pack_poly(ip.c[:, i])
                    w['sdre'], w['sdim'] = (sdre, sdim)
                    w['sdyr'], w['sdyi'] = (core.pack_s(y_sd[i].real), core.pack_s(y_sd[i].imag))
                    w['ipre'], w['ipim'] = (ipre, ipim)
                    w['ipyr'], w['ipyi'] = (core.pack_s(y_ip[i].real), core.pack_s(y_ip[i].imag))
            b_dicts.append(w)
        out_per_branch.append(b_dicts)
    return (out_per_branch[0], out_per_branch[1], out_per_branch[2])

def _apply_r13s_reply(cert, parts):
    vals = [int(x) for x in parts]
    if 'base' in cert:
        cert['base']['emode'] = vals[0]
    for bi, bk in enumerate(('b0', 'b1', 'b2')):
        off = 1 + 4 * bi
        cert[bk]['mode'] = vals[off]
        cert[bk]['trad'] = vals[off + 1]
        cert[bk]['k1'] = vals[off + 2]
        cert[bk]['k2'] = vals[off + 3]
        if vals[off] <= 8:
            cert[bk]['isre'] = ZERO_PACK
            cert[bk]['isim'] = ZERO_PACK
            cert[bk]['isyr'] = B
            cert[bk]['isyi'] = B
            cert[bk]['sdre'] = ZERO_PACK
            cert[bk]['sdim'] = ZERO_PACK
            cert[bk]['sdyr'] = B
            cert[bk]['sdyi'] = B
            cert[bk]['ipre'] = ZERO_PACK
            cert[bk]['ipim'] = ZERO_PACK
            cert[bk]['ipyr'] = B
            cert[bk]['ipyi'] = B
        elif vals[off] == 9:
            cert[bk]['sdre'] = ZERO_PACK
            cert[bk]['sdim'] = ZERO_PACK
            cert[bk]['sdyr'] = B
            cert[bk]['sdyi'] = B
            cert[bk]['ipre'] = ZERO_PACK
            cert[bk]['ipim'] = ZERO_PACK
            cert[bk]['ipyr'] = B
            cert[bk]['ipyi'] = B
    return cert

def _ucorner_ctx_from_udata(udata, P):
    N = P.c.shape[1]
    one = v3.tm_const(1.0, N)
    u = udata['u']
    u2 = udata['u2']
    u3 = v3.tm_mul(u2, u)
    x2 = udata['x2']
    x3 = udata['x3']
    mu2 = udata['mu2']
    mu3 = udata['mu3']
    inv_mu3 = udata['inv_mu3']
    s33W = udata['s33W']
    M = udata['M']
    M2 = v3.tm_mul(M, M)
    M4 = v3.tm_mul(M2, M2)
    mu3_2 = v3.tm_mul(mu3, mu3)
    mu2_2 = v3.tm_mul(mu2, mu2)
    s32W2 = v3.tm_mul(u2, mu3_2)
    s36W2 = v3.tm_mul(u2, mu2_2)
    W2 = v3.tm_mul(u2, v3.tm_mul(v3.tm_mul(mu3_2, mu3), x2))
    W4 = v3.tm_mul(W2, W2)
    x2s32 = inv_mu3
    x22s34 = v3.tm_mul(inv_mu3, inv_mu3)
    hX12 = v3.tm_sub(u2, one)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    hX23 = v3.tm_sub(M2, s32W2)
    P2 = v3.tm_mul(P, P)
    P3 = v3.tm_mul(P2, P)
    P6 = v3.tm_mul(P3, P3)
    D12 = v3.tm_sub(P2, one)
    rq = v3.tm_add(one, v3.tm_mul(s33W, P3))
    p3 = v3.tm_mul(v3.tm_mul(u3, P), P2)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    M2hX13 = v3.tm_mul(M2, hX13)
    C12 = v3.tm_mul(v3.tm_neg(v3.tm_mul(W2hX12, rq)), P2)
    M2rq = v3.tm_mul(M2, rq)
    P2M2p3 = v3.tm_mul(v3.tm_mul(P2, M2), p3)
    return (hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, D12, rq, C12, M2hX13, M2rq, P2M2p3)

def build_wit_B4_r13s(boxes):
    geoms, base_certs, udata = wit1._build_ucorner_base_wits(boxes)
    prc = np.array([(g[4] - B) / core.S64 for g in geoms], dtype=np.float64)
    pic = np.array([(g[5] - B) / core.S64 for g in geoms], dtype=np.float64)
    prad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    P = v3.tm_var(3, prc + 1j * pic, prad_f.astype(complex))
    ctx = _ucorner_ctx_from_udata(udata, P)
    rq = ctx[13]
    Q0, yq, okQ = wit1._solve_Q0_wit(udata['M'], rq)
    b0s, b1s, b2s = _build_r13s_3branches(*ctx, Q0)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not (udata['ok_all'][i] and okQ[i]):
            certs.append(None)
            qlines.append(None)
            continue
        qre, qim = core.pack_poly(Q0.c[:, i])
        c = dict(base=ub, prm=g[4], pim=g[5], prad=g[6], qre=qre, qim=qim, yqr=core.pack_s(yq[i].real), yqi=core.pack_s(yq[i].imag), b0=b0s[i], b1=b1s[i], b2=b2s[i])
        certs.append(c)
        vals = wit1._ubase_fields(ub) + [g[4], g[5], g[6], qre, qim, c['yqr'], c['yqi']] + _r13s_branch_fields(b0s[i]) + _r13s_branch_fields(b1s[i]) + _r13s_branch_fields(b2s[i])
        qlines.append('B4_R13S_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def build_wit_B7BULK_r13s(boxes):
    N = len(boxes)
    geoms = [core.box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / core.S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / core.S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / core.S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / core.S64 for g in geoms], dtype=np.float64)
    xirc = np.array([(g[4] - B) / core.S64 for g in geoms], dtype=np.float64)
    xiic = np.array([(g[5] - B) / core.S64 for g in geoms], dtype=np.float64)
    xirad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    Xi = v3.tm_var(3, xirc + 1j * xiic, xirad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, _) = wit1._solve_W_wit(x2, s3, x2c, s3c)
    s3Xi = v3.tm_mul(s3, Xi)
    P, yP, okP = wit1._tm_inv_wit(s3Xi)
    W2 = v3.tm_mul(W, W)
    W3 = v3.tm_mul(W2, W)
    W4 = v3.tm_mul(W2, W2)
    s33W = v3.tm_mul(s3_3, W)
    M = v3.tm_add(one, s33W)
    M2 = v3.tm_mul(M, M)
    M4 = v3.tm_mul(M2, M2)
    a23 = v3.tm_mul(x2_3, s3_6)
    x2s32 = v3.tm_mul(x2, s3_2)
    x22s34 = v3.tm_mul(x2_2, s3_4)
    hX12 = v3.tm_sub(v3.tm_mul(v3.tm_mul(x2_2, s3_6), W2), one)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    hX23 = v3.tm_sub(M2, v3.tm_mul(s3_2, W2))
    s36W2 = v3.tm_mul(s3_6, W2)
    P2 = v3.tm_mul(P, P)
    P3 = v3.tm_mul(P2, P)
    P6 = v3.tm_mul(P3, P3)
    D12 = v3.tm_sub(P2, one)
    rq = v3.tm_add(one, v3.tm_mul(s33W, P3))
    p3 = v3.tm_mul(v3.tm_mul(v3.tm_mul(v3.tm_mul(a23, s3_3), W3), P), P2)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    M2hX13 = v3.tm_mul(M2, hX13)
    C12 = v3.tm_mul(v3.tm_neg(v3.tm_mul(W2hX12, rq)), P2)
    M2rq = v3.tm_mul(M2, rq)
    P2M2p3 = v3.tm_mul(v3.tm_mul(P2, M2), p3)
    Q0, yq, okQ = wit1._solve_Q0_wit(M, rq)
    b0s, b1s, b2s = _build_r13s_3branches(hX12, hX13, hX23, x22s34, M2, W4, M4, s36W2, G1, p3, P2, P6, D12, rq, C12, M2hX13, M2rq, P2M2p3, Q0)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okP[i] and okQ[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = core.pack_poly(W.c[:, i])
        pre, pim = core.pack_poly(P.c[:, i])
        qre, qim = core.pack_poly(Q0.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirm=g[4], xiim=g[5], xirad=g[6], wre=wre, wim=wim, ywr=core.pack_s(yw[i].real), ywi=core.pack_s(yw[i].imag), pre=pre, pim=pim, ypr=core.pack_s(yP[i].real), ypi=core.pack_s(yP[i].imag), qre=qre, qim=qim, yqr=core.pack_s(yq[i].real), yqi=core.pack_s(yq[i].imag), b0=b0s[i], b1=b1s[i], b2=b2s[i])
        certs.append(c)
        vals = [c[k] for k in ('x2m', 'x2r', 's3m', 's3r', 'xirm', 'xiim', 'xirad', 'wre', 'wim', 'ywr', 'ywi', 'pre', 'pim', 'ypr', 'ypi', 'qre', 'qim', 'yqr', 'yqi')] + _r13s_branch_fields(b0s[i]) + _r13s_branch_fields(b1s[i]) + _r13s_branch_fields(b2s[i])
        qlines.append('B7BULK_R13S_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def build_wit_B7C_r13s(boxes):
    geoms, base_certs, udata = wit1._build_ucorner_base_wits(boxes)
    pirc = np.array([(g[4] - B) / core.S64 for g in geoms], dtype=np.float64)
    piic = np.array([(g[5] - B) / core.S64 for g in geoms], dtype=np.float64)
    pirad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    Pi = v3.tm_var(3, pirc + 1j * piic, pirad_f.astype(complex))
    P, yP, okP = wit1._tm_inv_wit(Pi)
    ctx = _ucorner_ctx_from_udata(udata, P)
    rq = ctx[13]
    Q0, yq, okQ = wit1._solve_Q0_wit(udata['M'], rq)
    b0s, b1s, b2s = _build_r13s_3branches(*ctx, Q0)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not (udata['ok_all'][i] and okP[i] and okQ[i]):
            certs.append(None)
            qlines.append(None)
            continue
        pre, pim = core.pack_poly(P.c[:, i])
        qre, qim = core.pack_poly(Q0.c[:, i])
        c = dict(base=ub, pirm=g[4], piim=g[5], pirad=g[6], pre=pre, pim=pim, ypr=core.pack_s(yP[i].real), ypi=core.pack_s(yP[i].imag), qre=qre, qim=qim, yqr=core.pack_s(yq[i].real), yqi=core.pack_s(yq[i].imag), b0=b0s[i], b1=b1s[i], b2=b2s[i])
        certs.append(c)
        vals = wit1._ubase_fields(ub) + [g[4], g[5], g[6], pre, pim, c['ypr'], c['ypi'], qre, qim, c['yqr'], c['yqi']] + _r13s_branch_fields(b0s[i]) + _r13s_branch_fields(b1s[i]) + _r13s_branch_fields(b2s[i])
        qlines.append('B7C_R13S_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def run_b4_r13s_tile_bfs(bx, max_depth=115, max_open=400000):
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
            ct = core.find_cut_tag('B4', b0)
            if ct is not None:
                cut_lines.append(f'CUT B4 {ct} ' + ' '.join((str(v) for v in b0)))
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
        cand_mask = wit2.fast_eval_B4(lo, hi)
        next_open = [rem[i] for i in np.nonzero(~cand_mask)[0].tolist()]
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = wit2.build_wit_B4_v2(cand_boxes)
            vp = [j for j, q in enumerate(qlines) if q is not None]
            failed_js = [j for j, q in enumerate(qlines) if q is None]
            if vp:
                ores = core.call_oracle([qlines[j] for j in vp], max_workers=1)
                for j, r in zip(vp, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        nd.kind = 'leaf'
                        nd.cert = ('std', core.apply_oracle_modes('B4_AUTO', certs[j], [int(x) for x in parts[1:]]))
                        n_leaves += 1
                    else:
                        failed_js.append(j)
            if failed_js:
                fb_bxs = [rem[cand_idx[j]][0] for j in failed_js]
                fcs, fqs = build_wit_B4_r13s(fb_bxs)
                fvp = [k for k, q in enumerate(fqs) if q is not None]
                still_bad = set((k for k, q in enumerate(fqs) if q is None))
                if fvp:
                    fores = core.call_oracle([fqs[k] for k in fvp], max_workers=1)
                    for k, r in zip(fvp, fores):
                        j = failed_js[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = ('r13s', _apply_r13s_reply(fcs[k], parts[1:]))
                            n_leaves += 1
                        else:
                            still_bad.add(k)
                for k in sorted(still_bad):
                    next_open.append(rem[cand_idx[failed_js[k]]])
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

def run_b7bulk_r13s_tile_bfs(bx, sw, max_depth=105, max_open=400000):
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
        cand_mask = wit2.fast_eval_B7BULK_v2(lo, hi)
        next_open = [rem[i] for i in np.nonzero(~cand_mask)[0].tolist()]
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = wit2.build_wit_B7BULK_v2(cand_boxes)
            vp = [j for j, q in enumerate(qlines) if q is not None]
            failed_js = [j for j, q in enumerate(qlines) if q is None]
            if vp:
                ores = core.call_oracle([qlines[j] for j in vp], max_workers=1)
                for j, r in zip(vp, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        nd.kind = 'leaf'
                        nd.cert = ('std', core.apply_oracle_modes('B7BULK_AUTO', certs[j], [int(x) for x in parts[1:]]))
                        n_leaves += 1
                    else:
                        failed_js.append(j)
            if failed_js:
                fb_bxs = [rem[cand_idx[j]][0] for j in failed_js]
                fcs, fqs = g4.build_wit_B7BULK_qmode2(fb_bxs)
                fvp = [k for k, q in enumerate(fqs) if q is not None]
                still2 = set((k for k, q in enumerate(fqs) if q is None))
                if fvp:
                    fores = core.call_oracle([fqs[k] for k in fvp], max_workers=1)
                    for k, r in zip(fvp, fores):
                        j = failed_js[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = ('std', core.apply_oracle_modes('B7BULK_AUTO', fcs[k], [int(x) for x in parts[1:]]))
                            n_leaves += 1
                        else:
                            still2.add(k)
                failed_js = [failed_js[k] for k in sorted(still2)]
            if failed_js:
                fb_bxs = [rem[cand_idx[j]][0] for j in failed_js]
                fcs, fqs = build_wit_B7BULK_r13s(fb_bxs)
                fvp = [k for k, q in enumerate(fqs) if q is not None]
                still3 = set((k for k, q in enumerate(fqs) if q is None))
                if fvp:
                    fores = core.call_oracle([fqs[k] for k in fvp], max_workers=1)
                    for k, r in zip(fvp, fores):
                        j = failed_js[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = ('r13s', _apply_r13s_reply(fcs[k], parts[1:]))
                            n_leaves += 1
                        else:
                            still3.add(k)
                for k in sorted(still3):
                    next_open.append(rem[cand_idx[failed_js[k]]])
                    n_ofail += 1
        if not next_open:
            frontier = []
            break
        if depth == max_depth or len(next_open) > max_open:
            return (root_node, len(next_open), n_leaves, n_cuts, n_ofail)
        new_f = []
        for b0, nd in next_open:
            best_ax = max(range(4), key=lambda ax: (b0[2 * ax + 1] - b0[2 * ax]) * sw[ax])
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

def run_b7c_r13s_tile_bfs(bx, max_depth=125, max_open=400000):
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
            ct = core.find_cut_tag('B7C', b0)
            if ct is not None:
                cut_lines.append(f'CUT B7C {ct} ' + ' '.join((str(v) for v in b0)))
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
        cand_mask = g4.fast_eval_B7C_v4(lo, hi)
        if (~cand_mask).any():
            cand_mask = cand_mask | v3.eval_B4_X7S7(lo, hi, skip_omega_balls=None, invert_P=True)
        next_open = [rem[i] for i in np.nonzero(~cand_mask)[0].tolist()]
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = wit2.build_wit_B7C_v2(cand_boxes)
            vp = [j for j, q in enumerate(qlines) if q is not None]
            failed_js = [j for j, q in enumerate(qlines) if q is None]
            if vp:
                ores = core.call_oracle([qlines[j] for j in vp], max_workers=1)
                for j, r in zip(vp, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        nd.kind = 'leaf'
                        nd.cert = ('pi', core.apply_oracle_modes('B7C_AUTO', certs[j], [int(x) for x in parts[1:]]))
                        n_leaves += 1
                    else:
                        failed_js.append(j)
            if failed_js:
                fb_bxs = [rem[cand_idx[j]][0] for j in failed_js]
                fcs, fqs = build_wit_B7C_r13s(fb_bxs)
                fvp = [k for k, q in enumerate(fqs) if q is not None]
                still_bad = set((k for k, q in enumerate(fqs) if q is None))
                if fvp:
                    fores = core.call_oracle([fqs[k] for k in fvp], max_workers=1)
                    for k, r in zip(fvp, fores):
                        j = failed_js[k]
                        b0, nd = rem[cand_idx[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            nd.kind = 'leaf'
                            nd.cert = ('r13s', _apply_r13s_reply(fcs[k], parts[1:]))
                            n_leaves += 1
                        else:
                            still_bad.add(k)
                for k in sorted(still_bad):
                    next_open.append(rem[cand_idx[failed_js[k]]])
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

def _fmt_cert_r13s(chart, item):
    kind, c = item
    if chart == 'B4':
        return f'B4AnyBoxCert.{kind} {core.fmt_record(c)}'
    elif chart == 'B7BULK':
        return f'B7BulkAnyBoxCert.{kind} {core.fmt_record(c)}'
    else:
        return f'B7cR13SAnyBoxCert.{kind} {core.fmt_record(c)}'
R13S_META = {'B4': ('B4AnyBoxCert', 'checkB4AnyBox', 'checkB4AnyBoxList', 'okB4AnyLeaf', 'okB4Cut'), 'B7BULK': ('B7BulkAnyBoxCert', 'checkB7BulkAnyBox', 'checkB7BulkAnyBoxList', 'okB7BulkAnyLeaf', 'okB7BulkCut'), 'B7C': ('B7cR13SAnyBoxCert', 'checkB7cR13SAnyBox', 'checkB7cR13SAnyBoxList', 'okB7cR13SAnyLeaf', 'okB7cCut')}

def write_r13s_shard(out_path, mod_name, chart, root_box, tree, chunk_size=10):
    cty, chk_one, chk_list, ok_leaf, ok_cut = R13S_META[chart]
    certs = []
    tree.collect_certs(certs)
    chunks = [certs[i:i + chunk_size] for i in range(0, len(certs), chunk_size)]
    lines = ['import CaseIpB2SheetWR13S_v1', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}', '', 'open Smale6AllMasses.CaseIpB2.SheetWKernel', 'open Smale6AllMasses.CaseIpB2.SheetWXi', 'open Smale6AllMasses.CaseIpB2.SheetWPi', 'open Smale6AllMasses.CaseIpB2.SheetWUCorner', 'open Smale6AllMasses.CaseIpB2.SheetWGlobalTree', 'open Smale6AllMasses.CaseIpB2.SheetWPiUInvP', 'open Smale6AllMasses.CaseIpB2.SheetWR13S', '', f'def shardRoot : Box4I := {core.box_to_lean(root_box)}', '']
    for ci, ch in enumerate(chunks):
        lines.append(f'def c_{ci} : List {cty} := [')
        for j, c in enumerate(ch):
            sep = ',' if j + 1 < len(ch) else ''
            lines.append(f'  {_fmt_cert_r13s(chart, c)}{sep}')
        lines.append(']')
        lines.append(f'theorem ok_{ci} : {chk_list} c_{ci} = true := by decide +kernel')
        lines.append('')
    if not chunks:
        lines.append(f'def allCerts : List {cty} := []')
        lines.append(f'theorem all_ok : {chk_list} allCerts = true := rfl')
    else:

        def _cat_expr(lo_i, hi_i):
            if lo_i + 1 == hi_i:
                return f'c_{lo_i}'
            m = (lo_i + hi_i) // 2
            return f'({_cat_expr(lo_i, m)} ++ {_cat_expr(m, hi_i)})'

        def _cat_pf(lo_i, hi_i):
            if lo_i + 1 == hi_i:
                return f'ok_{lo_i}'
            m = (lo_i + hi_i) // 2
            return f'(list_all_append_true {chk_one} _ _ {_cat_pf(lo_i, m)} {_cat_pf(m, hi_i)})'
        lines.append(f'def allCerts : List {cty} := {_cat_expr(0, len(chunks))}')
        lines.append(f'theorem all_ok : {chk_list} allCerts = true := {_cat_pf(0, len(chunks))}')
    lines.append('')
    lines.append(f'def shardTree : BTree := {tree.to_lean_expr()}')
    lines.append(f'theorem cover_ok : checkTreeCover {ok_leaf} {ok_cut} shardTree shardRoot allCerts = true := by decide +kernel')
    lines.append('')
    lines.append(f'end Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}')
    txt = '\n'.join(lines) + '\n'
    assert all((ord(ch) < 128 for ch in txt))
    open(out_path, 'w').write(txt)
    return (len(certs), len(chunks))
