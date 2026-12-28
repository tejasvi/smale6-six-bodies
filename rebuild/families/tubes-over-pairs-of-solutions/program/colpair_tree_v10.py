"""As version 9, with cross leaves: tiles on which a solution meets its collinear partner."""
#!/usr/bin/env python3
import os
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v9 as V9  # noqa: E402
import crossleaf_v1 as XL  # noqa: E402
V8 = V9.V8
V2 = V8.V2
CP, V3, FD, P7 = V2.CP, V2.V3, V2.FD, V2.P7
LX = FD.LX
SC, fl, ce = FD.SC, FD.fl, FD.ce
CROSS = os.environ.get("COL_CROSS", "1") == "1"
USE_Q = os.environ.get("COL_CROSS_Q", "1") == "1"


def cross_try(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, zm, cv, start, eps, st):
    r = V3.RTRIV
    if not all(LX.tm2_absLb(cv[k]) > r for k in range(2, 7)):
        CP.bump(st, "xfail", "sgn")
        return None
    C = XL.cross_fit(zm, eps, x2c_i / SC, hw2_i / SC, x3c_i / SC, hw3_i / SC, use_q=USE_Q)
    if C is None:
        CP.bump(st, "xfail", "fit")
        return None
    T0 = dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i)
    ek, beta, DrUb, wub, qub = XL.cross_terms(T0, cv, r, C)
    req = [q + q // 64 + 4 for q in XL.cross_req(ek, beta, wub, qub, r)]
    res2 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, start, req)
    if not res2[0]:
        CP.bump(st, "xfail", "tune_" + str(res2[4])[:12])
        return None
    sc = [int(s) for s in res2[3]]
    ok, why = XL.cross_ok(dict(T0, rTube=res2[2], sc=sc), cv, r, C)
    if not ok:
        CP.bump(st, "xfail", why)
        return None
    st["CROSS"] = st.get("CROSS", 0) + 1
    CP.bump(st, "src", "cross")
    return dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i, Y=Y_lin_i, rCert=res2[1], rTube=res2[2], sc=sc, near=False,
                cv=[cv[k] for k in range(2, 7)], cross=XL.cross_json(C))


def leaf_try_x(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st):
    """= colpair_tree_v1.leaf_try (same NEAR / FAR / enlargement logic) + the CROSS attempt when Krawczyk passed but no class fits."""
    x2c_i, hw2_i = P7.frac_i80((x2lo + x2hi) / 2), P7.frac_i80((x2hi - x2lo) / 2)
    x3c_i, hw3_i = P7.frac_i80((x3lo + x3hi) / 2), P7.frac_i80((x3hi - x3lo) / 2)
    w = FD.build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi)
    if w is None:
        return None, z_seed
    z_cub_i, Y_lin_i, zm, base_sc = w
    cv = V3.cv_approx(eps, x2c_i, hw2_i, x3c_i, hw3_i)
    if cv is None:
        return None, zm
    res = CP.exact_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc)
    kind, use, tag = None, None, None
    start = base_sc
    if res[0]:
        if CP.SCP != "base":
            start = [max(s / SC, 1e-300) for s in res[3]]
        kind = V3.near_far(z_cub_i, res[2], res[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
        use, tag = res, ("pf" if res[4].startswith("pf_") else "base")
        if kind is None:
            req = V3.near_req(z_cub_i, cv)
            res2 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, start, req)
            if res2[0] and V3.near_far(z_cub_i, res2[2], res2[3], cv, x2c_i, hw2_i, x3c_i, hw3_i) == "NEAR":
                kind, use, tag = "NEAR", res2, "near"
    else:
        st["fail"][res[4][:20]] = st["fail"].get(res[4][:20], 0) + 1
    if kind is not None and use is res:
        old = CP.tube_abs(res[2], res[3])
        for lg in P7.FAR_TARGETS:
            t = 1 << (80 - lg)
            res3 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, start, [t] * 7)
            if res3[0]:
                new = CP.tube_abs(res3[2], res3[3])
                if all(new[k] >= old[k] for k in range(7)) and any(new[k] > old[k] for k in range(7)):
                    k3 = V3.near_far(z_cub_i, res3[2], res3[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
                    if k3 is not None:
                        kind, use, tag = k3, res3, "enl"
                        st["enlarged"] = st.get("enlarged", 0) + 1
                        break
    if kind is None:
        if CROSS and res[0]:
            rec = cross_try(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, zm, cv, start, eps, st)
            if rec is not None:
                return rec, zm
        return None, zm
    CP.bump(st, "src", tag)
    rec = dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i, Y=Y_lin_i, rCert=use[1], rTube=use[2],
               sc=[int(s) for s in use[3]], near=(kind == "NEAR"), cv=[cv[k] for k in range(2, 7)])
    return rec, zm


_orig_retune = CP.retune


def retune_x(rec, req, giver):
    """= colpair_tree_v1.retune; a CROSS leaf keeps its CrossData and must pass crossOk after the re-tune."""
    if "cross" not in rec:
        return _orig_retune(rec, req, giver)
    req2 = [max(req[k], fl(rec["rTube"] * rec["sc"][k], SC)) for k in range(7)]
    cv = V3.cv_approx(CP.EPS, rec["x2c"], rec["hw2"], rec["x3c"], rec["hw3"])
    if cv is None:
        return None
    C = XL.cross_from_json(rec["cross"])
    for src in (rec["sc"], giver["sc"]):
        base = [max(s / SC, 1e-300) for s in src]
        res = V3.tune_near(rec["x2c"], rec["hw2"], rec["x3c"], rec["hw3"], rec["zCub"], rec["Y"], base, req2)
        if not res[0]:
            continue
        sc = [int(s) for s in res[3]]
        if not XL.cross_ok(dict(rec, rTube=res[2], sc=sc), cv, V3.RTRIV, C)[0]:
            continue
        return res[1], res[2], sc
    return None


V8._orig_leaf_try = leaf_try_x
CP.retune = retune_x
if __name__ == "__main__":
    V9.main()
