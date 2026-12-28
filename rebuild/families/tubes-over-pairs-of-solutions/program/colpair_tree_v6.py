"""As version 5, with the exact tuning of a tile in integers where float arithmetic overflows."""
#!/usr/bin/env python3
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v5 as V5  # noqa: E402
CP = V5.V4.V3c.V2.CP
LX, FD = CP.LX, CP.FD
SC, fl, ce = CP.SC, CP.fl, CP.ce
FCAP = 10 ** 300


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
                M[i, c] = (u_qc / SC if u_qc < FCAP * SC else 1e300) + 1e-18   # v6: overflow-safe (int/int true division = v1's value)
                rho_n += ce(u_qc * sc_cur[c], sc_cur[i])
            if 100 * rho_n >= 60 * SC:
                bad = True
            rho_nums.append(rho_n)
        M_last = M
        if bad:
            if mult_num == 23:
                return False, 0, 0, "rho=%.3f" % (max(rho_nums) / SC), M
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


CP.try_sc_full = try_sc_full
if __name__ == "__main__":
    V5.V2.main()
