"""Trees of tiles with one rule for the column scales and a repair of the seams between neighbouring tiles."""
#!/usr/bin/env python3
import os
import sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import pair_tree_v7 as P7  # noqa: E402
import same_numbers as SN  # noqa: E402
V3, FD, G2 = P7.V3, P7.FD, P7.G2
LX, T5, FT = FD.LX, FD.T5, FD.FT
SC = FD.SC
fl, ce = FD.fl, FD.ce
SCP = os.environ.get("SCP", "pf")
REPAIR = os.environ.get("COL_SEAM_REPAIR", "1") == "1"
MARGIN = Fraction(os.environ.get("COL_SEAM_MARGIN", "1/8"))
EPS = tuple(1 if c == "+" else -1 for c in sys.argv[3]) if len(sys.argv) > 3 else None
assert SCP in ("pf", "pfonly", "base"), SCP


def bump(st, key, sub=None):
    if sub is None:
        st[key] = st.get(key, 0) + 1
    else:
        d = st.setdefault(key, {})
        d[sub] = d.get(sub, 0) + 1


# ---------------------------------------------------------------- exact tile tune (= fdef_tile_v1.exact_fdef_tune conditions)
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
                M[i, c] = u_qc / float(SC) + 1e-18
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


def pf_from(M, base_sc):
    """= the PF vector of fdef_tile_v1.exact_fdef_tune (10 power steps from base_sc, clip to [med 1e-3, med 1e3])."""
    v = np.array(base_sc, dtype=np.float64)
    for _ in range(10):
        v = SN.mul(M, v)
        nrm = float(np.linalg.norm(v))
        if nrm > 0:
            v /= nrm
    med = float(np.median(v))
    v = np.clip(v, med * 1e-3, med * 1e3)
    return [max(1, FT.f64_to_i80(float(s))) for s in v]


def exact_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc):
    """returns (ok, rCert, rTube, sc, info) like fdef_tile_v1.exact_fdef_tune, with the SCP scale policy."""
    if not (hw2_i > 0 and hw3_i > 0 and all(p[1] >= 0 for p in z_cub_i)):
        return False, 0, 0, None, "pos"
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    fs = FD.evalFdef_Hyb(z_cub_i, x2_3, x3_3)
    yf_ubs = [T5.rowDotF_Hyb(Y_lin_i[i], *fs) for i in range(7)]
    ctx = (x2_2, x3_2, z_cub_i, Y_lin_i, yf_ubs)
    sc_base = [max(1, FT.f64_to_i80(s)) for s in base_sc]
    r0 = try_sc_full(ctx, sc_base)
    if SCP == "base":
        if r0[0]:
            return True, r0[1], r0[2], sc_base, r0[3]
        if r0[3] == "modeC_fail":      # fdef_tile_v1 semantics: no PF retry after a Mode C failure
            return False, 0, 0, None, r0[3]
        sc_pf = pf_from(r0[4], base_sc)
        r1 = try_sc_full(ctx, sc_pf)
        if r1[0]:
            return True, r1[1], r1[2], sc_pf, "pf_" + r1[3]
        return False, 0, 0, None, "pf_" + r1[3]
    sc_pf = pf_from(r0[4], base_sc)
    r1 = try_sc_full(ctx, sc_pf)
    if r1[0]:
        return True, r1[1], r1[2], sc_pf, "pf_" + r1[3]
    if SCP == "pf" and r0[0]:
        return True, r0[1], r0[2], sc_base, r0[3]
    return False, 0, 0, None, "pf_" + r1[3]


def tube_abs(rt, sc):
    return [fl(rt * sc[k], SC) for k in range(7)]


# ---------------------------------------------------------------- leaf
def leaf_try(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st):
    """= pair_tree_v7.leaf_try with exact_tune (SCP policy); returns (record or None, new seed)."""
    x2c_i, hw2_i = P7.frac_i80((x2lo + x2hi) / 2), P7.frac_i80((x2hi - x2lo) / 2)
    x3c_i, hw3_i = P7.frac_i80((x3lo + x3hi) / 2), P7.frac_i80((x3hi - x3lo) / 2)
    w = FD.build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi)
    if w is None:
        return None, z_seed
    z_cub_i, Y_lin_i, zm, base_sc = w
    cv = V3.cv_approx(eps, x2c_i, hw2_i, x3c_i, hw3_i)
    if cv is None:
        return None, zm
    res = exact_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc)
    kind, use, tag = None, None, None
    start = base_sc
    if res[0]:
        if SCP != "base":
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
        old = tube_abs(res[2], res[3])
        for lg in P7.FAR_TARGETS:
            t = 1 << (80 - lg)
            res3 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, start, [t] * 7)
            if res3[0]:
                new = tube_abs(res3[2], res3[3])
                if all(new[k] >= old[k] for k in range(7)) and any(new[k] > old[k] for k in range(7)):
                    k3 = V3.near_far(z_cub_i, res3[2], res3[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
                    if k3 is not None:
                        kind, use, tag = k3, res3, "enl"
                        st["enlarged"] = st.get("enlarged", 0) + 1
                        break
    if kind is None:
        return None, zm
    bump(st, "src", tag)
    rec = dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i, Y=Y_lin_i, rCert=use[1], rTube=use[2],
               sc=[int(s) for s in use[3]], near=(kind == "NEAR"), cv=[cv[k] for k in range(2, 7)])
    return rec, zm


def coord_needs(a, b, axis_x2, smA, shA, smB, shB, fvA, fvB):
    """per coordinate (needed b tube, current b tube) for direction a -> b (absolute SC units)."""
    out = []
    for i in range(7):
        a0, a1, a2, a3, ea = G2.edge_poly_1d_exact(a["zCub"][i], axis_x2, fvA, smA, shA)
        b0, b1, b2, b3, eb = G2.edge_poly_1d_exact(b["zCub"][i], axis_x2, fvB, smB, shB)
        diff = (G2.norm1(G2.c80_sub(a0, b0)) + G2.norm1(G2.c80_sub(a1, b1)) + G2.norm1(G2.c80_sub(a2, b2)) +
                G2.norm1(G2.c80_sub(a3, b3)) + ea + eb)
        rcA = ce(a["rCert"] * a["sc"][i], SC)
        rtB = fl(b["rTube"] * b["sc"][i], SC)
        need = diff + rcA
        out.append((int(need + need * MARGIN) + 4, rtB))
    return out


def seg_params(T1, T2, axis_x2, segLo, segHi):
    mid = fl(segLo + segHi, 2)
    half = fl(segHi - segLo, 2)
    tc1, hw1 = (T1["x3c"], T1["hw3"]) if axis_x2 else (T1["x2c"], T1["hw2"])
    tc2, hw2 = (T2["x3c"], T2["hw3"]) if axis_x2 else (T2["x2c"], T2["hw2"])
    return fl((mid - tc1) * SC, hw1), fl(half * SC, hw1), fl((mid - tc2) * SC, hw2), fl(half * SC, hw2)


def retune(rec, req, giver):
    """re-tune leaf rec with tube >= req per coordinate (own sc start, then the giver's sc); new (rCert, rTube, sc) or None."""
    req2 = [max(req[k], fl(rec["rTube"] * rec["sc"][k], SC)) for k in range(7)]
    cv = V3.cv_approx(EPS, rec["x2c"], rec["hw2"], rec["x3c"], rec["hw3"])
    if cv is None:
        return None
    want = "NEAR" if rec["near"] else "FAR"
    for src in (rec["sc"], giver["sc"]):
        base = [max(s / SC, 1e-300) for s in src]
        res = V3.tune_near(rec["x2c"], rec["hw2"], rec["x3c"], rec["hw3"], rec["zCub"], rec["Y"], base, req2)
        if not res[0]:
            continue
        if V3.near_far(rec["zCub"], res[2], res[3], cv, rec["x2c"], rec["hw2"], rec["x3c"], rec["hw3"]) != want:
            continue
        return res[1], res[2], [int(s) for s in res[3]]
    return None


def verify(nd):
    """re-check every seam inside a subtree (bottom-up)."""
    t = nd["type"]
    if t == "leaf":
        return True
    if t == "splitX":
        if not (verify(nd["left"]) and verify(nd["right"])):
            return False
        ls = P7.edges(nd["left"], "R")
        lo = min(T["x3c"] - T["hw3"] for T in ls)
        hi = max(T["x3c"] + T["hw3"] for T in ls)
        return G2.check_strip_exact(ls, P7.edges(nd["right"], "L"), True, lo, hi)
    if not (verify(nd["bot"]) and verify(nd["top"])):
        return False
    ls = P7.edges(nd["bot"], "T")
    lo = min(T["x2c"] - T["hw2"] for T in ls)
    hi = max(T["x2c"] + T["hw2"] for T in ls)
    return G2.check_strip_exact(ls, P7.edges(nd["top"], "B"), False, lo, hi)


def repair(A, B, splitx, lo, hi, st):
    ls = P7.edges(A, "R" if splitx else "T")
    rs = P7.edges(B, "L" if splitx else "B")
    axis_x2 = splitx
    saved = {}
    i = j = 0
    cur = lo
    while i < len(ls) and j < len(rs):
        T1, T2 = ls[i], rs[j]
        h1 = (T1["x3c"] + T1["hw3"]) if axis_x2 else (T1["x2c"] + T1["hw2"])
        h2 = (T2["x3c"] + T2["hw3"]) if axis_x2 else (T2["x2c"] + T2["hw2"])
        nxt = min(h1, h2)
        if not (cur < nxt):
            break
        if not G2.check_subseg_exact(T1, T2, axis_x2, cur, nxt):
            sm1, sh1, sm2, sh2 = seg_params(T1, T2, axis_x2, cur, nxt)
            d12 = coord_needs(T1, T2, axis_x2, sm1, sh1, sm2, sh2, 1, -1)
            d21 = coord_needs(T2, T1, axis_x2, sm2, sh2, sm1, sh1, -1, 1)
            g12 = max(n / max(c, 1) for n, c in d12)
            g21 = max(n / max(c, 1) for n, c in d21)
            order = ((T2, T1, d12), (T1, T2, d21)) if g12 <= g21 else ((T1, T2, d21), (T2, T1, d12))
            for (recv, giver, needs) in order:
                key = id(recv)
                if key not in saved:
                    saved[key] = (recv, recv["rCert"], recv["rTube"], list(recv["sc"]))
                new = retune(recv, [n for n, _ in needs], giver)
                if new is not None:
                    recv["rCert"], recv["rTube"], recv["sc"] = new
                    bump(st, "seamrepair")
                    if G2.check_subseg_exact(T1, T2, axis_x2, cur, nxt):
                        break
        cur = nxt
        if h1 == h2:
            i += 1
            j += 1
        elif h1 < h2:
            i += 1
        else:
            j += 1
    ok = G2.check_strip_exact(ls, rs, axis_x2, lo, hi) and verify(A) and verify(B)
    if not ok:
        for (rec, rc, rt, sc) in saved.values():
            rec["rCert"], rec["rTube"], rec["sc"] = rc, rt, sc
        bump(st, "seamrepair_fail")
    else:
        bump(st, "seamrepair_ok")
    return ok


# ---------------------------------------------------------------- tree (= pair_tree_v7.build + repair before the retries)
def build(z_seed, eps, x2lo, x2hi, x3lo, x3hi, line, depth, maxdepth, st, force=0):
    if "scp" not in st:
        st["scp"] = "%s/repair%d/margin%s" % (SCP, int(REPAIR), MARGIN)
    if force <= 0:
        rec, z_seed = leaf_try(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st)
        if rec is not None:
            st["NEAR" if rec["near"] else "FAR"] += 1
            st["depth"][depth] = st["depth"].get(depth, 0) + 1
            return dict(type="leaf", tile=rec)
    if depth >= maxdepth:
        st["dead"].append([str(x2lo), str(x2hi), str(x3lo), str(x3hi)])
        return None
    if V3.straddles(line, x2lo, x2hi, x3lo, x3hi):
        w_acr = (x2hi - x2lo) if line == "x2" else (x3hi - x3lo)
        h_al = (x3hi - x3lo) if line == "x2" else (x2hi - x2lo)
        along = (h_al > V3.HMAX) or (h_al > w_acr * P7.RATIO)
        splitx = (not along) if line == "x2" else along
    else:
        splitx = (x2hi - x2lo) >= (x3hi - x3lo)
    fA = fB = max(force - 1, 0)
    for attempt in range(P7.SEAM_TRIES):
        if splitx:
            xm = (x2lo + x2hi) / 2
            A = build(z_seed, eps, x2lo, xm, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fA)
            B = build(z_seed, eps, xm, x2hi, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            lo, hi = P7.frac_i80(x3lo), P7.frac_i80(x3hi)
            ok = G2.check_strip_exact(P7.edges(A, "R"), P7.edges(B, "L"), True, lo, hi)
            node = dict(type="splitX", xMid=P7.frac_i80(xm), left=A, right=B)
        else:
            ym = (x3lo + x3hi) / 2
            A = build(z_seed, eps, x2lo, x2hi, x3lo, ym, line, depth + 1, maxdepth, st, force=fA)
            B = build(z_seed, eps, x2lo, x2hi, ym, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            lo, hi = P7.frac_i80(x2lo), P7.frac_i80(x2hi)
            ok = G2.check_strip_exact(P7.edges(A, "T"), P7.edges(B, "B"), False, lo, hi)
            node = dict(type="splitY", yMid=P7.frac_i80(ym), bot=A, top=B)
        if not ok and REPAIR:
            ok = repair(A, B, splitx, lo, hi, st)
        if ok:
            return node
        st["seamfail"] += 1
        A0 = (node["left"] if splitx else node["bot"])["type"]
        B0 = (node["right"] if splitx else node["top"])["type"]
        if attempt + 1 < P7.SEAM_TRIES and depth + 1 < maxdepth:
            if attempt == 0:
                fA = 1 if A0 == "leaf" else fA
                fB = 1 if B0 == "leaf" else fB
            else:
                fA, fB = 2, 2
            continue
        st["dead"].append(["seam", str(x2lo), str(x2hi), str(x3lo), str(x3hi)])
        return None
    return None


P7.build = build
P7.leaf_try = leaf_try
if __name__ == "__main__":
    P7.main()
