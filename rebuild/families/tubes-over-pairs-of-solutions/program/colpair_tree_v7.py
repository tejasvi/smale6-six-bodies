"""As version 6, safe against numbers too large for float arithmetic."""
#!/usr/bin/env python3
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v6 as V6  # noqa: E402
import same_numbers as SN  # noqa: E402
V5 = V6.V5
CP = V5.V4.V3c.V2.CP
V3 = CP.V3
LX, FD, T5, FT = CP.LX, CP.FD, CP.T5, CP.FT
SC, fl, ce = CP.SC, CP.fl, CP.ce
FCAP = 10 ** 300


def rfmt(x):
    return ("%.3f" % (x / SC)) if x < FCAP * SC else "big"


def try_sc_full(ctx, sc_cur):
    """= fdef_tile_v1.exact_fdef_tune.try_sc with the same exact conditions; also returns M (|I - Y J| bounds, last mult tried)."""
    x2_2, x3_2, z_cub_i, Y_lin_i, yf_ubs = ctx
    alpha_i = max(ce(yf_ubs[i] * SC, sc_cur[i]) for i in range(7))
    M_last = None
    for mult_num in (23, 35, 60):
        r_tube_i = max((alpha_i * mult_num) // 10 + (1 << 24), 1 << 28)
        uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc_cur[i], SC)) for i in range(7)]
        J = FD.evalJDef_TM2(uTube, x2_2, x3_2)
        rho_nums = []
        M = np.zeros((7, 7), dtype=np.float64)
        bad = False
        for i in range(7):
            r = Y_lin_i[i]
            rho_n = 0
            for c in range(7):
                ms = FD.COL_ROWS_DEF[c]
                acc = LX.tm2_mulLin(r[ms[0]], J[(ms[0], c)])
                for m in ms[1:]:
                    acc = LX.tm2_add(acc, LX.tm2_mulLin(r[m], J[(m, c)]))
                q = LX.tm2_subFromC(LX.C_ONE, acc) if c == i else acc
                u_qc = LX.tm2_absUb(q)
                M[i, c] = (u_qc / SC if u_qc < FCAP * SC else 1e300) + 1e-18   # v6 fix
                rho_n += ce(u_qc * sc_cur[c], sc_cur[i])
            if 100 * rho_n >= 60 * SC:
                bad = True
            rho_nums.append(rho_n)
        M_last = M
        if bad:
            if mult_num == 23:
                return False, 0, 0, "rho=%s" % rfmt(max(rho_nums)), M   # v7 fix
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
            if not (10 < rtI and 0 < rcLoI and 100 * rcI < 70 * rtI and 100 * rho_nums[i] < 60 * SC and
                    100 * (yf_ubs[i] + ce(rho_nums[i] * rtI, SC)) < 85 * rtI and
                    yf_ubs[i] + ce(rho_nums[i] * rcLoI, SC) < rcLoI):
                ok_k = False
                break
        if not ok_k:
            continue
        uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc_cur[i], SC)) for i in range(7)]
        okc, why = FD.modeC_kill_exact(uCert, x2_2, x3_2)
        if not okc:
            return False, 0, 0, "modeC_fail", M
        return True, r_cert_i, r_tube_i, "ok_%.3f_%s" % (max(rho_nums) / SC, why), M
    return False, 0, 0, "kraw", M_last


def pf_from(M, base_sc):
    """= the PF vector of fdef_tile_v1.exact_fdef_tune (10 power steps from base_sc, clip to [med 1e-3, med 1e3])."""
    v = np.array(base_sc, dtype=np.float64)
    for _ in range(10):
        v = SN.mul(M, v)
        nrm = float(np.linalg.norm(v))
        if nrm > 0:
            v /= nrm
    if not np.all(np.isfinite(v)):   # v7 fix: an overflowing power iteration falls back to the base scales
        return [max(1, FT.f64_to_i80(float(s))) for s in base_sc]
    med = float(np.median(v))
    v = np.clip(v, med * 1e-3, med * 1e3)
    return [max(1, FT.f64_to_i80(float(s))) for s in v]


def tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, req):
    """Krawczyk with the tube forced to contain the collinear tube: rTube * sc_k >= req_k, PF weights iterated."""
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    fs = FD.evalFdef_Hyb(z_cub_i, x2_3, x3_3)
    yf = [T5.rowDotF_Hyb(Y_lin_i[i], *fs) for i in range(7)]
    v = np.array(base_sc, dtype=float)
    for _ in range(10):
        v = v / max(v)
        sc = [max(1, FT.f64_to_i80(float(s))) for s in v]
        r_tube_i = max(ce((req[k] + 2) * SC, sc[k]) + 2 for k in range(7))
        r_tube_i = max(r_tube_i, 1 << 28)
        uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc[i], SC)) for i in range(7)]
        J = FD.evalJDef_TM2(uTube, x2_2, x3_2)
        M = np.zeros((7, 7)); rho = []
        for i in range(7):
            r = Y_lin_i[i]; rn = 0
            for c in range(7):
                ms = FD.COL_ROWS_DEF[c]
                acc = LX.tm2_mulLin(r[ms[0]], J[(ms[0], c)])
                for m in ms[1:]:
                    acc = LX.tm2_add(acc, LX.tm2_mulLin(r[m], J[(m, c)]))
                q = LX.tm2_subFromC(LX.C_ONE, acc) if c == i else acc
                u = LX.tm2_absUb(q); M[i, c] = (u / SC if u < FCAP * SC else 1e300) + 1e-18   # v7 fix
                rn += ce(u * sc[c], sc[i])
            rho.append(rn)
        if all(100 * rn < 60 * SC for rn in rho):
            r_cert_req = 1 << 22
            for i in range(7):
                rc_lo_need = ce((yf[i] + 2) * SC, SC - rho[i]) + 4
                r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok = all(10 < fl(r_tube_i * sc[i], SC) and 0 < fl(r_cert_i * sc[i], SC) and
                     100 * ce(r_cert_i * sc[i], SC) < 70 * fl(r_tube_i * sc[i], SC) and
                     100 * (yf[i] + ce(rho[i] * fl(r_tube_i * sc[i], SC), SC)) < 85 * fl(r_tube_i * sc[i], SC) and
                     yf[i] + ce(rho[i] * fl(r_cert_i * sc[i], SC), SC) < fl(r_cert_i * sc[i], SC) for i in range(7))
            if ok:
                uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc[i], SC)) for i in range(7)]
                okc, why = FD.modeC_kill_exact(uCert, x2_2, x3_2)
                if okc:
                    return True, r_cert_i, r_tube_i, sc, "near_ok_%.3f" % (max(rho) / SC)
                return False, 0, 0, None, "modeC_fail"
        # PF update biased to the requirement: weights proportional to req and to the PF vector
        w = SN.mul(M, v)
        if not np.all(np.isfinite(w)):   # v7 fix: overflowing PF update -> give up (the tile is split)
            return False, 0, 0, None, "near_nonfinite"
        w = w / max(np.max(w), 1e-300)
        rq = np.array([max(req[k], 1) for k in range(7)], dtype=float)
        rq = rq / rq.max()
        v = np.clip(np.maximum(w, rq), 1e-9, None)
    return False, 0, 0, None, "near_rho"


CP.try_sc_full = try_sc_full
CP.pf_from = pf_from
V3.tune_near = tune_near
if __name__ == "__main__":
    V5.V2.main()
