"""As version 7, with a corrected step for the tangent on very small tiles."""
#!/usr/bin/env python3
import os
import sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v7 as V7  # noqa: E402
V5 = V7.V5
V3c = V5.V4.V3c
V2 = V3c.V2
CP, FD, V3, P7, G2 = V2.CP, V2.FD, V2.V3, V2.P7, V2.G2
XSPLIT = os.environ.get("COL_XSPLIT", "0") == "1"
XW = Fraction(1, 2 ** int(os.environ.get("COL_XSPLIT_W", "18")))
XH = Fraction(1, 2 ** int(os.environ.get("COL_XSPLIT_H", "15")))
FLAG = dict(class_tried=False)


def tangent(z, x2, x3, d):
    """v8: dz along d = (dx2, dx3) by central differences along d / max|d| (step 1e-7), rescaled by max|d|."""
    n = max(abs(d[0]), abs(d[1]))
    if n == 0:
        return np.zeros_like(z)
    u = (d[0] / n, d[1] / n)
    e = 1e-7
    Fp, _ = FD.fdef_point(z, x2 + e * u[0], x3 + e * u[1])
    Fm, _ = FD.fdef_point(z, x2 - e * u[0], x3 - e * u[1])
    _, J0 = FD.fdef_point(z, x2, x3)
    try:
        return -np.linalg.solve(J0, (Fp - Fm) / (2 * e)) * n
    except np.linalg.LinAlgError:
        return np.zeros_like(z)


_orig_near_far = V3.near_far


def near_far_flag(*a, **k):
    FLAG["class_tried"] = True
    return _orig_near_far(*a, **k)


_orig_leaf_try = V2.orig_leaf_try


def leaf_try_flag(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st):
    FLAG["class_tried"] = False
    rec, zm = _orig_leaf_try(z_seed, eps, x2lo, x2hi, x3lo, x3hi, st)
    st["_lastfail"] = None if rec is not None else ("class" if FLAG["class_tried"] else "kraw")
    return rec, zm


def build(seed, eps, x2lo, x2hi, x3lo, x3hi, line, depth, maxdepth, st, force=0):
    """= colpair_tree_v1.build with (z, point) seeds and leaf_try2."""
    if "scp" not in st:
        st["scp"] = "%s/repair%d/margin%s/seedcont/v8tangent/xsplit%d" % (CP.SCP, int(CP.REPAIR), CP.MARGIN, int(XSPLIT))
    if force <= 0:
        st["_lastfail"] = None   # v8: a failed seed continuation is not a classification failure
        rec, seed = V2.leaf_try2(seed, eps, x2lo, x2hi, x3lo, x3hi, st)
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
        if XSPLIT and st.get("_lastfail") == "class":
            if (x2hi - x2lo) > XW:
                splitx = True
            elif (x3hi - x3lo) > XH:
                splitx = False
            st["xsplit"] = st.get("xsplit", 0) + 1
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


V3c.tangent = tangent
V3.near_far = near_far_flag
V2.orig_leaf_try = leaf_try_flag
V2.build = build
if __name__ == "__main__":
    V2.main()
