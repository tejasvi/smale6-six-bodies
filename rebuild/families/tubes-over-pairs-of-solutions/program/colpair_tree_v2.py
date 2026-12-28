"""As version 1, with a safe continuation of the start value from tile to tile."""
#!/usr/bin/env python3
import json
import os
import sys
import time
from fractions import Fraction
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v1 as CP  # noqa: E402
P7, V3, FD, G2 = CP.P7, CP.V3, CP.FD, CP.G2
STAT = dict(steps=0, fails=0)


def newton_count(z, x2, x3, iters=6):
    """Fdef Newton at (x2, x3) from z; returns (z, converged) with convergence |dz| < 1e-13 (1 + |z|)."""
    z = z.copy()
    for _ in range(iters):
        F, J = FD.fdef_point(z, x2, x3)
        try:
            dz = np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            return z, False
        z = z - dz
        if not np.all(np.isfinite(z)):
            return z, False
        if np.max(np.abs(dz)) < 1e-13 * (1 + np.max(np.abs(z))):
            return z, True
    return z, False


def continue_root(z, p0, p1, hmin=2.0 ** -16):
    """adaptive continuation of an Fdef root from parameter point p0 to p1 (real) with the full-step / two-half-steps identity check."""
    p0 = np.array(p0, dtype=float)
    p1 = np.array(p1, dtype=float)
    if np.max(np.abs(p1 - p0)) == 0.0:
        zz, ok = newton_count(z, p1[0], p1[1])
        return zz if ok else None
    t, h = 0.0, 0.5
    z = z.copy()
    while t < 1.0:
        h = min(h, 1.0 - t)
        pa = p0 + (t + h) * (p1 - p0)
        pm = p0 + (t + h / 2) * (p1 - p0)
        zf, okf = newton_count(z, pa[0], pa[1])
        good = okf
        if good:
            zm, okm = newton_count(z, pm[0], pm[1])
            zh, okh = (newton_count(zm, pa[0], pa[1]) if okm else (zm, False))
            good = okm and okh and np.max(np.abs(zh - zf)) <= 1e-9 * (1 + np.max(np.abs(zf)))
        STAT["steps"] += 1
        if good:
            t += h
            z = zf
            h = min(2 * h, 0.5)
        else:
            h /= 2
            if h < hmin:
                STAT["fails"] += 1
                return None
    return z


orig_leaf_try = CP.leaf_try


def leaf_try2(seed, eps, x2lo, x2hi, x3lo, x3hi, st):
    """seed = (z, (x2, x3)): continue z to this tile's centre first; returns (record or None, (new seed z, its point))."""
    z, pt = seed
    c = (float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2))
    zc = continue_root(z, pt, c)
    if zc is None:
        st["seedfail"] = st.get("seedfail", 0) + 1
        return None, (z, pt)
    rec, zm = orig_leaf_try(zc, eps, x2lo, x2hi, x3lo, x3hi, st)
    return rec, (zm, c)


def build(seed, eps, x2lo, x2hi, x3lo, x3hi, line, depth, maxdepth, st, force=0):
    """= colpair_tree_v1.build with (z, point) seeds and leaf_try2."""
    if "scp" not in st:
        st["scp"] = "%s/repair%d/margin%s/seedcont" % (CP.SCP, int(CP.REPAIR), CP.MARGIN)
    if force <= 0:
        rec, seed = leaf_try2(seed, eps, x2lo, x2hi, x3lo, x3hi, st)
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
            A = build(seed, eps, x2lo, xm, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fA)
            B = build(seed, eps, xm, x2hi, x3lo, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            lo, hi = P7.frac_i80(x3lo), P7.frac_i80(x3hi)
            ok = G2.check_strip_exact(P7.edges(A, "R"), P7.edges(B, "L"), True, lo, hi)
            node = dict(type="splitX", xMid=P7.frac_i80(xm), left=A, right=B)
        else:
            ym = (x3lo + x3hi) / 2
            A = build(seed, eps, x2lo, x2hi, x3lo, ym, line, depth + 1, maxdepth, st, force=fA)
            B = build(seed, eps, x2lo, x2hi, ym, x3hi, line, depth + 1, maxdepth, st, force=fB) if A is not None else None
            if A is None or B is None:
                return None
            lo, hi = P7.frac_i80(x2lo), P7.frac_i80(x2hi)
            ok = G2.check_strip_exact(P7.edges(A, "T"), P7.edges(B, "B"), False, lo, hi)
            node = dict(type="splitY", yMid=P7.frac_i80(ym), bot=A, top=B)
        if not ok and CP.REPAIR:
            ok = CP.repair(A, B, splitx, lo, hi, st)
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


def main():
    """= pair_tree_v7.main with the start seed continued (adaptive, identity-checked) from PAIR_CENTRE to the box centre."""
    cid, kgen = int(sys.argv[1]), int(sys.argv[2])
    eps = [1 if ch == "+" else -1 for ch in sys.argv[3]]
    x2lo, x2hi, x3lo, x3hi = [Fraction(s) for s in sys.argv[4:8]]
    line, maxdepth, out = sys.argv[8], int(sys.argv[9]), sys.argv[10]
    spath, skey = os.environ["PAIR_SEEDS"].rsplit(":", 1)
    xc, yc = [float(Fraction(v)) for v in os.environ["PAIR_CENTRE"].split(",")]
    Z = np.load(spath)[skey].astype(np.complex128)
    z0 = FD.newton_fdef(Z[kgen].copy(), xc, yc)
    tx, ty = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    z = continue_root(z0, (xc, yc), (tx, ty)) if z0 is not None else None
    st = dict(NEAR=0, FAR=0, depth={}, fail={}, dead=[], seamfail=0)
    t0 = time.time()
    tree = build((z, (tx, ty)), eps, x2lo, x2hi, x3lo, x3hi, line, 0, maxdepth, st) if z is not None else None
    if z is None:
        st["dead"].append(["startseed", str(x2lo), str(x2hi), str(x3lo), str(x3hi)])
    st["wall_s"] = round(time.time() - t0, 1)
    st["ok"] = tree is not None
    st["leaves"] = P7.count(tree) if tree is not None else 0
    st["seedcont"], st["seedcontfail"] = STAT["steps"], STAT["fails"]
    summary = dict(cid=cid, kgen=kgen, eps=sys.argv[3], box=[str(x2lo), str(x2hi), str(x3lo), str(x3hi)],
                   rtriv=V3.RTRIV, **{k: v for k, v in st.items() if k != "dead"}, ndead=len(st["dead"]), dead=st["dead"][:10])
    print(json.dumps(summary))
    json.dump(dict(summary=summary, tree=tree), open(out, "w"))


if __name__ == "__main__":
    main()
