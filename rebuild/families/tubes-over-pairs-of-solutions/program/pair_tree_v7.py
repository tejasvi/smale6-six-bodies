"""As pair_tree_v3.py, with larger tubes around the solution and with start values from a file."""
#!/usr/bin/env python3
import json
import sys
import time
from fractions import Fraction
import numpy as np

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import pair_tree_v3 as V3  # noqa: E402
if __import__('os').environ.get('PAIR_RTRIV'):
    V3.RTRIV = int(__import__('os').environ['PAIR_RTRIV'])
FD, LX, T5, FT = V3.FD, V3.LX, V3.T5, V3.FT
SC, fl, ce = V3.SC, V3.fl, V3.ce
PAR = FD.PAR
sys.path.insert(1, PAR)
import gen_hpure_giant354_hyb_v2 as G2  # noqa: E402  (seam mirrors: check_strip_exact etc.)


def frac_i80(q):
    v = q * SC
    assert v.denominator == 1, "non-dyadic coordinate"
    return int(v)


FAR_TARGETS = tuple(int(v) for v in __import__('os').environ.get('PAIR_FAR_TARGETS', '30,34,38').split(','))  # v6


def leaf_try(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st):
    """returns (record or None, new seed)."""
    x2c_i, hw2_i = frac_i80((x2lo + x2hi) / 2), frac_i80((x2hi - x2lo) / 2)
    x3c_i, hw3_i = frac_i80((x3lo + x3hi) / 2), frac_i80((x3hi - x3lo) / 2)
    w = FD.build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi)
    if w is None:
        return None, z_seed
    z_cub_i, Y_lin_i, zm, base_sc = w
    cv = V3.cv_approx(eps, x2c_i, hw2_i, x3c_i, hw3_i)
    if cv is None:
        return None, zm
    res = FD.exact_fdef_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc)
    kind, use = None, None
    if res[0]:
        kind = V3.near_far(z_cub_i, res[2], res[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
        use = res
        if kind is None:
            req = V3.near_req(z_cub_i, cv)
            res2 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, req)
            if res2[0] and V3.near_far(z_cub_i, res2[2], res2[3], cv, x2c_i, hw2_i, x3c_i, hw3_i) == "NEAR":
                kind, use = "NEAR", res2
    else:
        st["fail"][res[4][:20]] = st["fail"].get(res[4][:20], 0) + 1
    if kind is not None and use is res:
        # v6: enlarge the default (tiny) tube: target radius 2^-lg (absolute, all coordinates); keep it if the leaf still classifies
        for lg in FAR_TARGETS:
            t = 1 << (80 - lg)
            res3 = V3.tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, [t] * 7)
            if res3[0] and res3[2] > res[2]:
                k3 = V3.near_far(z_cub_i, res3[2], res3[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
                if k3 is not None:
                    kind, use = k3, res3
                    st["enlarged"] = st.get("enlarged", 0) + 1
                    break
    if kind is None:
        return None, zm
    rec = dict(x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i, zCub=z_cub_i, Y=Y_lin_i, rCert=use[1], rTube=use[2],
               sc=[int(s) for s in use[3]], near=(kind == "NEAR"), cv=[cv[k] for k in range(2, 7)])
    return rec, zm


def edges(nd, side):
    t = nd["type"]
    if t == "leaf":
        return [nd["tile"]]
    if side == "R":
        return edges(nd["right"], "R") if t == "splitX" else edges(nd["bot"], "R") + edges(nd["top"], "R")
    if side == "L":
        return edges(nd["left"], "L") if t == "splitX" else edges(nd["bot"], "L") + edges(nd["top"], "L")
    if side == "T":
        return edges(nd["left"], "T") + edges(nd["right"], "T") if t == "splitX" else edges(nd["top"], "T")
    return edges(nd["left"], "B") + edges(nd["right"], "B") if t == "splitX" else edges(nd["bot"], "B")


RATIO = 1 << int(__import__('os').environ.get('PAIR_RATIO_LOG2', '14'))   # v5: along-line split when height > width * RATIO
SEAM_TRIES = int(__import__('os').environ.get('PAIR_SEAM_TRIES', '3'))     # v5: seam failure -> force-split retries
if __import__('os').environ.get('PAIR_HMAX_LOG2'):
    V3.HMAX = Fraction(1, 1 << int(__import__('os').environ['PAIR_HMAX_LOG2']))


def build(z_seed, eps, x2lo, x2hi, x3lo, x3hi, line, depth, maxdepth, st, force=0):
    # force = number of levels to split before trying a leaf (v5; v4 had a bool)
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
        # v5: split ALONG the line also when the tile is much taller than wide (h > w * RATIO), so tall thin
        # straddling tiles whose Krawczyk / NEAR check fails because of their height can shrink in height too.
        w_acr = (x2hi - x2lo) if line == "x2" else (x3hi - x3lo)
        h_al = (x3hi - x3lo) if line == "x2" else (x2hi - x2lo)
        along = (h_al > V3.HMAX) or (h_al > w_acr * RATIO)
        splitx = (not along) if line == "x2" else along
    else:
        splitx = (x2hi - x2lo) >= (x3hi - x3lo)
    fA = fB = max(force - 1, 0)
    for attempt in range(SEAM_TRIES):
        if splitx:
            xm = (x2lo + x2hi) / 2
            A = build(z_seed, eps, x2lo, xm, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fA)
            B = build(z_seed, eps, xm, x2hi, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            ok = G2.check_strip_exact(edges(A, "R"), edges(B, "L"), True, frac_i80(x3lo), frac_i80(x3hi))
            node = dict(type="splitX", xMid=frac_i80(xm), left=A, right=B)
        else:
            ym = (x3lo + x3hi) / 2
            A = build(z_seed, eps, x2lo, x2hi, x3lo, ym, line, depth + 1, maxdepth, st, force=fA)
            B = build(z_seed, eps, x2lo, x2hi, ym, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            ok = G2.check_strip_exact(edges(A, "T"), edges(B, "B"), False, frac_i80(x2lo), frac_i80(x2hi))
            node = dict(type="splitY", yMid=frac_i80(ym), bot=A, top=B)
        if ok:
            return node
        st["seamfail"] += 1
        A0 = (node["left"] if splitx else node["bot"])["type"]
        B0 = (node["right"] if splitx else node["top"])["type"]
        if attempt + 1 < SEAM_TRIES and depth + 1 < maxdepth:
            # retry 1: split the leaf children once more; retry 2: split both children two more levels
            if attempt == 0:
                fA = 1 if A0 == "leaf" else fA
                fB = 1 if B0 == "leaf" else fB
            else:
                fA, fB = 2, 2
            continue
        st["dead"].append(["seam", str(x2lo), str(x2hi), str(x3lo), str(x3hi)])
        return None
    return None


def count(nd):
    return 1 if nd["type"] == "leaf" else sum(count(nd[k]) for k in ("left", "right", "bot", "top") if k in nd)


def main():
    cid, kgen = int(sys.argv[1]), int(sys.argv[2])
    eps = [1 if ch == "+" else -1 for ch in sys.argv[3]]
    x2lo, x2hi, x3lo, x3hi = [Fraction(s) for s in sys.argv[4:8]]
    line, maxdepth, out = sys.argv[8], int(sys.argv[9]), sys.argv[10]
    seed_spec = __import__("os").environ.get("PAIR_SEEDS")   # v7: "path.npz:key" (all roots at the centre), with PAIR_CENTRE "x,y"
    if seed_spec:
        spath, skey = seed_spec.rsplit(":", 1)
        xc, yc = [float(Fraction(v)) for v in __import__("os").environ["PAIR_CENTRE"].split(",")]
        Z = np.load(spath)[skey].astype(np.complex128)
    else:
        meta = {m["cid"]: m for m in json.load(open(PAR + "/hpure_giant354_bfs_meta_v1.json"))}
        b = [float(Fraction(s)) for s in meta[cid]["box"]]
        xc, yc = (b[0] + b[1]) / 2, (b[2] + b[3]) / 2
        Z = np.load(PAR + "/hpure_giant354_bfs_seeds_v1.npz")[f"c{cid}"].astype(np.complex128)
    z = FD.newton_fdef(Z[kgen].copy(), xc, yc)
    tx, ty = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    for s in range(1, 41):
        t = s / 40
        z = FD.newton_fdef(z, (1 - t) * xc + t * tx, (1 - t) * yc + t * ty, iters=20)
    st = dict(NEAR=0, FAR=0, depth={}, fail={}, dead=[], seamfail=0)
    t0 = time.time()
    tree = build(z, eps, x2lo, x2hi, x3lo, x3hi, line, 0, maxdepth, st)
    st["wall_s"] = round(time.time() - t0, 1)
    st["ok"] = tree is not None
    st["leaves"] = count(tree) if tree is not None else 0
    summary = dict(cid=cid, kgen=kgen, eps=sys.argv[3], box=[str(x2lo), str(x2hi), str(x3lo), str(x3hi)],
                   rtriv=V3.RTRIV, **{k: v for k, v in st.items() if k != "dead"}, ndead=len(st["dead"]), dead=st["dead"][:10])
    print(json.dumps(summary))
    json.dump(dict(summary=summary, tree=tree), open(out, "w"))


if __name__ == "__main__":
    main()
