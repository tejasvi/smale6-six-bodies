import fast_exact_tile_v1 as FT
import gen_hpure_giant354_hyb_v2 as G2
import lean_exact_check_v3 as LX
import lean_exact_check_tm5_v2 as T5
import numpy as np
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
SC = LX.SC
fl = LX.fl
ce = LX.ce
def check_r3_kill_tm2_exact(uCert, x2_2, x3_2) -> bool:
    W2, W3 = (uCert[0], uCert[1])
    a = LX.tm2_mul(LX.tm2_mul(uCert[2], uCert[2]), uCert[2])
    b = LX.tm2_mul(LX.tm2_mul(uCert[3], uCert[3]), uCert[3])
    c = LX.tm2_mul(LX.tm2_mul(uCert[4], uCert[4]), uCert[4])
    d = LX.tm2_mul(LX.tm2_mul(uCert[5], uCert[5]), uCert[5])
    e = LX.tm2_mul(LX.tm2_mul(uCert[6], uCert[6]), uCert[6])
    A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(W2, W3), x2_2), x3_2)
    iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, W2), LX.tm2_mul(x2_2, W3)))
    d1 = LX.tm2_half(LX.tm2_add(A, iB))
    n2 = LX.tm2_mul(LX.tm2_sub(W3, x3_2), LX.tm2_subFromC(LX.C_ONE, d))
    den2 = LX.tm2_mul(d1, LX.tm2_sub(a, e))
    P2 = LX.tm2_mul(n2, LX.tm2_conj(den2))
    im2, re2 = (LX.tm2_encIm(P2), LX.tm2_encRe(P2))
    if 0 < im2[0] or im2[1] < 0 or re2[1] < 0:
        return True
    n3 = LX.tm2_mul(LX.tm2_sub(x2_2, W2), LX.tm2_subFromC(LX.C_ONE, b))
    den3 = LX.tm2_mul(d1, LX.tm2_sub(c, e))
    P3t = LX.tm2_mul(n3, LX.tm2_conj(den3))
    im3, re3 = (LX.tm2_encIm(P3t), LX.tm2_encRe(P3t))
    if 0 < im3[0] or im3[1] < 0 or re3[1] < 0:
        return True
    den3Sq = LX.tm2_mul(den3, LX.tm2_conj(den3))
    gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3t, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
    return 0 < gap[0]
def exact_check_tile_hyb_v6(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, kill_kind, need_sigma):
    if not (hw2_i > 0 and hw3_i > 0 and all((p[1] >= 0 for p in z_cub_i))):
        return (False, None, 'pos')
    x2_3, x3_3 = (LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i))
    x2_2, x3_2 = (LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i))
    f0, f1, f2, f3, f4, f5, f6 = T5.evalF7_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [T5.rowDotF_Hyb(Y_lin_i[i], f0, f1, f2, f3, f4, f5, f6) for i in range(7)]

    def eval_M_and_rho(sc_cur, mult_num):
        alpha_i = max((ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7)))
        r_tube_i = max(alpha_i * mult_num // 10 + (1 << 24), 1 << 28)
        uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_cur[i], SC)) for i in range(7)]
        J = LX.evalJ7Sparse_TM2(uTube, x2_2, x3_2)
        M = np.zeros((7, 7), dtype=np.float64)
        rho_nums = []
        for i in range(7):
            r = Y_lin_i[i]
            rn = 0
            for c in range(7):
                ms = LX.COL_ROWS[c]
                acc = LX.tm2_mulLin(r[ms[0]], J[ms[0], c])
                for m in ms[1:]:
                    acc = LX.tm2_add(acc, LX.tm2_mulLin(r[m], J[m, c]))
                q = LX.tm2_subFromC(LX.C_ONE, acc) if c == i else acc
                u_qc = LX.tm2_absUb(q)
                M[i, c] = u_qc / float(SC) + 1e-18
                rn += ce(u_qc * sc_cur[c], sc_cur[i])
            rho_nums.append(rn)
        return (M, rho_nums, r_tube_i, uTube)

    def finish_tile(sc_cur, mult_list):
        best = None
        for idx_m, mult_num in enumerate(mult_list):
            M, rho_nums, r_tube_i, uTube = eval_M_and_rho(sc_cur, mult_num)
            if any((100 * rn >= 60 * SC for rn in rho_nums)):
                if idx_m == 0:
                    return (False, None, f'rho={max(rho_nums) / SC:.3f}', M)
                break
            r_cert_req = 1 << 22
            for i in range(7):
                rc_lo_need = ce((yf_ubs[i] + 2) * SC, SC - rho_nums[i]) + 4
                r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc_cur[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok_k = all((10 < fl(r_tube_i * sc_cur[i], SC) and 0 < fl(r_cert_i * sc_cur[i], SC) and (100 * ce(r_cert_i * sc_cur[i], SC) < 70 * fl(r_tube_i * sc_cur[i], SC)) and (100 * rho_nums[i] < 60 * SC) and (100 * (yf_ubs[i] + ce(rho_nums[i] * fl(r_tube_i * sc_cur[i], SC), SC)) < 85 * fl(r_tube_i * sc_cur[i], SC)) and (yf_ubs[i] + ce(rho_nums[i] * fl(r_cert_i * sc_cur[i], SC), SC) < fl(r_cert_i * sc_cur[i], SC)) for i in range(7)))
            if not ok_k:
                if idx_m == 0:
                    return (False, None, 'kraw', M)
                break
            best = (r_cert_i, r_tube_i, uTube, rho_nums)
        if best is None:
            return (False, None, 'kraw', None)
        r_cert_i, r_tube_i, uTube, rho_nums = best
        if need_sigma or kill_kind == 3:
            A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(uTube[0], uTube[1]), x2_2), x3_2)
            iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, uTube[0]), LX.tm2_mul(x2_2, uTube[1])))
            d0 = LX.tm2_half(LX.tm2_sub(A, iB))
            d1 = LX.tm2_half(LX.tm2_add(A, iB))
            if not (0 < LX.tm2_absLb(d0) and 0 < LX.tm2_absLb(d1)):
                return (False, None, 'd0d1_nz', None)
        kk_out = kill_kind
        if kill_kind == 0:
            uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc_cur[i], SC)) for i in range(7)]
            W2, W3 = (uCert[0], uCert[1])
            a = LX.tm2_mul(LX.tm2_mul(uCert[2], uCert[2]), uCert[2])
            b = LX.tm2_mul(LX.tm2_mul(uCert[3], uCert[3]), uCert[3])
            c = LX.tm2_mul(LX.tm2_mul(uCert[4], uCert[4]), uCert[4])
            A = LX.tm2_add(LX.tm2_sub(LX.tm2_sub(W2, W3), x2_2), x3_2)
            iB = LX.tm2_muli(LX.tm2_sub(LX.tm2_mul(x3_2, W2), LX.tm2_mul(x2_2, W3)))
            d0 = LX.tm2_half(LX.tm2_sub(A, iB))
            d1 = LX.tm2_half(LX.tm2_add(A, iB))
            N = LX.tm2_sub(LX.tm2_mul(d1, a), LX.tm2_mul(d0, b))
            d10mN = LX.tm2_sub(iB, N)
            n2 = LX.tm2_mul(LX.tm2_sub(W3, x3_2), d10mN)
            den2 = LX.tm2_mul(d1, LX.tm2_sub(LX.tm2_mul(iB, a), N))
            n3 = LX.tm2_mul(LX.tm2_sub(x2_2, W2), d10mN)
            den3 = LX.tm2_mul(d1, LX.tm2_sub(LX.tm2_mul(iB, c), N))
            P2t = LX.tm2_mul(n2, LX.tm2_conj(den2))
            P3t = LX.tm2_mul(n3, LX.tm2_conj(den3))
            p2im, p3im = (LX.tm2_encIm(P2t), LX.tm2_encIm(P3t))
            p2re, p3re = (LX.tm2_encRe(P2t), LX.tm2_encRe(P3t))
            den3Sq = LX.tm2_mul(den3, LX.tm2_conj(den3))
            gap = LX.tm2_encRe(LX.tm2_sub(LX.tm2_mul(P3t, LX.tm2_sub(x3_2, x2_2)), LX.tm2_sc(2, LX.tm2_mul(x2_2, den3Sq))))
            std_ok = 0 < p2im[0] or p2im[1] < 0 or 0 < p3im[0] or (p3im[1] < 0) or (p2re[1] < 0) or (p3re[1] < 0) or (0 < gap[0])
            if not std_ok:
                if G2.check_genuine_kill_factored_exact(uCert, x2_2, x3_2):
                    kk_out = 0
                elif check_r3_kill_tm2_exact(uCert, x2_2, x3_2):
                    kk_out = 5
                else:
                    return (False, None, 'mass_kill', None)
        elif kill_kind == 1:
            rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
            Ls = [LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x2_3), LX.tm3_subFromC(LX.C_I, x2_3)), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x2_3), LX.tm3_subFromC(LX.C_NEGI, x2_3)), LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x3_3), LX.tm3_subFromC(LX.C_I, x3_3)), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x3_3), LX.tm3_subFromC(LX.C_NEGI, x3_3)), LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(x2_3, x3_3))]
            if not (LX.tm3_absUb(LX.tm3_sub(z_cub_i[0], x2_3)) < rts[0] and LX.tm3_absUb(LX.tm3_sub(z_cub_i[1], x3_3)) < rts[1]):
                return (False, None, 'col_W', None)
            for idx, L in enumerate(Ls):
                v0, R = (z_cub_i[2 + idx], rts[2 + idx])
                fUb = LX.tm3_absUb(LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v0, v0), L), LX.C_FOUR))
                v0_2, l_2 = (LX.tm3_toTM2(v0), LX.tm3_toTM2(L))
                lUb = LX.tm2_absUb(l_2)
                lb = LX.tm2_absLb(LX.tm2_sc(2, LX.tm2_mul(v0_2, l_2)))
                if not (0 < R and R < LX.tm2_absLb(v0_2) and (0 < lb) and (fUb * SC + ce(lUb * R, SC) * R < lb * R)):
                    return (False, None, f'col_v{idx}', None)
        elif kill_kind == 2:
            rts = [fl(85 * fl(r_tube_i * sc_cur[i], SC), 100) for i in range(7)]
            if not (LX.tm3_absUb(LX.tm3_add(z_cub_i[0], x2_3)) < rts[0] and LX.tm3_absUb(LX.tm3_add(z_cub_i[1], x3_3)) < rts[1]):
                return (False, None, 'rk_W', None)
            L2 = LX.tm3_neg(LX.tm3_addC(LX.tm3_mul(x2_3, x2_3), LX.C_ONE))
            L3 = LX.tm3_neg(LX.tm3_addC(LX.tm3_mul(x3_3, x3_3), LX.C_ONE))
            L23 = LX.tm3_neg(LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(x2_3, x3_3)))

            def chk1d(v0, L, R):
                fUb = LX.tm3_absUb(LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v0, v0), L), LX.C_FOUR))
                v0_2, l_2 = (LX.tm3_toTM2(v0), LX.tm3_toTM2(L))
                lUb = LX.tm2_absUb(l_2)
                lb = LX.tm2_absLb(LX.tm2_sc(2, LX.tm2_mul(v0_2, l_2)))
                return 0 < R and R < LX.tm2_absLb(v0_2) and (0 < lb) and (fUb * SC + ce(lUb * R, SC) * R < lb * R)
            r2m = min(rts[2], rts[3]) - LX.tm3_absUb(LX.tm3_sub(z_cub_i[2], z_cub_i[3]))
            r3m = min(rts[4], rts[5]) - LX.tm3_absUb(LX.tm3_sub(z_cub_i[4], z_cub_i[5]))
            if not (chk1d(z_cub_i[2], L2, r2m) and chk1d(z_cub_i[4], L3, r3m) and chk1d(z_cub_i[6], L23, rts[6])):
                return (False, None, 'rk_v', None)
        elif kill_kind == 3:

            def ok_pair(p, q, scp, scq):
                rcp = ce(r_cert_i * scp, SC)
                rtq = fl(r_tube_i * scq, SC)
                pc = ([(c[0], -c[1]) for c in p[0]], p[1])
                return LX.tm3_absUb(LX.tm3_sub(pc, q)) + rcp < rtq
            if not (ok_pair(z_cub_i[0], z_cub_i[0], sc_cur[0], sc_cur[0]) and ok_pair(z_cub_i[1], z_cub_i[1], sc_cur[1], sc_cur[1]) and ok_pair(z_cub_i[2], z_cub_i[3], sc_cur[2], sc_cur[3]) and ok_pair(z_cub_i[3], z_cub_i[2], sc_cur[3], sc_cur[2]) and ok_pair(z_cub_i[4], z_cub_i[5], sc_cur[4], sc_cur[5]) and ok_pair(z_cub_i[5], z_cub_i[4], sc_cur[5], sc_cur[4]) and ok_pair(z_cub_i[6], z_cub_i[6], sc_cur[6], sc_cur[6])):
                return (False, None, 'sig_fix', None)
        return (True, dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i, Y=Y_lin_i, rCert=r_cert_i, rTube=r_tube_i, sc=sc_cur, killKind=kk_out, needSigma=need_sigma, max_rho=max(rho_nums) / float(SC)), 'r3_ok' if kk_out == 5 else 'ok', None)
    sc_base = [max(1, FT.f64_to_i80(s)) for s in base_sc]
    ok, rec, inf, M = finish_tile(sc_base, (23, 50, 120))
    if ok:
        return (True, rec, inf)
    if M is None:
        return (False, None, inf)
    try:
        w, vecs = np.linalg.eig(M)
    except np.linalg.LinAlgError:
        return (False, None, inf)
    idx = int(np.argmax(np.abs(w)))
    sr = float(np.abs(w[idx]))
    if sr > 35.0:
        return (False, None, f'pf6_sr={sr:.2f}')
    vec = np.abs(vecs[:, idx].real)
    vec = np.maximum(vec / max(float(np.max(vec)), 1e-30), 1e-06)
    base_arr = np.array(base_sc, dtype=np.float64)
    v_sm = vec * (float(np.median(base_arr)) / max(float(np.median(vec)), 1e-30))
    v_sm = np.clip(v_sm, 0.35 * base_arr, 2.8 * base_arr)
    sc_sm = [max(1, FT.f64_to_i80(float(s))) for s in v_sm]
    ok1, rec1, inf1, M1 = finish_tile(sc_sm, (23, 50, 120))
    if ok1:
        return (True, rec1, inf1)
    M_use = M1 if M1 is not None else M
    try:
        w2, vecs2 = np.linalg.eig(M_use)
        i2 = int(np.argmax(np.abs(w2)))
        if float(np.abs(w2[i2])) > 6.0:
            return (False, None, f'pf6_sr2={float(np.abs(w2[i2])):.2f}')
        vec2 = np.abs(vecs2[:, i2].real)
        vec2 = np.maximum(vec2 / max(float(np.max(vec2)), 1e-30), 1e-06)
    except np.linalg.LinAlgError:
        vec2 = vec
    scale_top = max(float(max(base_sc)), 1.0)
    sc_pf = [max(1 << 36, FT.f64_to_i80(float(vec2[i] * scale_top))) for i in range(7)]
    ok2, rec2, inf2, _ = finish_tile(sc_pf, (23, 50, 120))
    if ok2:
        return (True, rec2, inf2)
    return (False, None, f'pf6_{inf2}')
