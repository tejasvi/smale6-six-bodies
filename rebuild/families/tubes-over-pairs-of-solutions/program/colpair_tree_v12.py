"""Search of one certificate: a tree of tiles over a rectangle in (x2, x3) that follows one solution near its crossing with a collinear solution. Entry program; the versions below it each add one step. Call: colpair_tree_v12.py cell root triv signs x2lo x2hi x3lo x3hi none 44 OUT.json"""
#!/usr/bin/env python3
import json
import os
import sys
import time
from fractions import Fraction
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v11 as V11  # noqa: E402
V10 = V11.V10
V9, V2 = V10.V9, V10.V2
FD, V3, P7, CP = V2.FD, V2.V3, V2.P7, V2.CP
SC = FD.SC
TOL = float(os.environ.get("COL_PAIR_TOL", "1e-7"))
_cross_try = V10.cross_try


def cross_try_paired(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, zm, cv, start, eps, st):
    xc, yc = x2c_i / SC, x3c_i / SC
    zn = FD.newton_fdef(V3.colval(eps, xc, yc).copy(), xc, yc)
    if zn is None or not np.all(np.isfinite(zn)) or float(np.max(np.abs(zn - zm))) > TOL * (1.0 + float(np.max(np.abs(zm)))):
        CP.bump(st, "xfail", "pairing")
        st["pairflag"] = st.get("pairflag", 0) + 1
        return None
    return _cross_try(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, zm, cv, start, eps, st)


def main():
    """= colpair_tree_v9.main with the (a) start option."""
    cid, kgen = int(sys.argv[1]), int(sys.argv[2])
    eps = [1 if ch == "+" else -1 for ch in sys.argv[3]]
    x2lo, x2hi, x3lo, x3hi = [Fraction(s) for s in sys.argv[4:8]]
    line, maxdepth, out = sys.argv[8], int(sys.argv[9]), sys.argv[10]
    tx, ty = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    cn = os.environ.get("COL_START_COLNEWTON")
    via = os.environ.get("COL_START_VIA")
    start = ""
    if cn:
        px, py = [float(Fraction(v)) for v in cn.split(",")]
        zp = FD.newton_fdef(V3.colval(eps, px, py).copy(), px, py)
        z = V2.continue_root(zp, (px, py), (tx, ty)) if zp is not None else None
        start = "colnewton:" + cn
    else:
        spath, skey = os.environ["PAIR_SEEDS"].rsplit(":", 1)
        xc, yc = [float(Fraction(v)) for v in os.environ["PAIR_CENTRE"].split(",")]
        Z = np.load(spath)[skey].astype(np.complex128)
        z0 = FD.newton_fdef(Z[kgen].copy(), xc, yc)
        if via and z0 is not None:
            vx, vy = [float(Fraction(v)) for v in via.split(",")]
            zv = V2.continue_root(z0, (xc, yc), (vx, vy))
            z = V2.continue_root(zv, (vx, vy), (tx, ty)) if zv is not None else None
            start = "via:" + via
        else:
            z = V2.continue_root(z0, (xc, yc), (tx, ty)) if z0 is not None else None
    st = dict(NEAR=0, FAR=0, depth={}, fail={}, dead=[], seamfail=0)
    t0 = time.time()
    tree = V2.build((z, (tx, ty)), eps, x2lo, x2hi, x3lo, x3hi, line, 0, maxdepth, st) if z is not None else None
    if z is None:
        st["dead"].append(["startseed", str(x2lo), str(x2hi), str(x3lo), str(x3hi)])
    st["wall_s"] = round(time.time() - t0, 1)
    st["ok"] = tree is not None
    st["leaves"] = P7.count(tree) if tree is not None else 0
    st["seedcont"], st["seedcontfail"] = V2.STAT["steps"], V2.STAT["fails"]
    st["start"] = start
    summary = dict(cid=cid, kgen=kgen, eps=sys.argv[3], box=[str(x2lo), str(x2hi), str(x3lo), str(x3hi)],
                   rtriv=V3.RTRIV, **{k: v for k, v in st.items() if k != "dead"}, ndead=len(st["dead"]), dead=st["dead"][:10])
    print(json.dumps(summary))
    json.dump(dict(summary=summary, tree=tree), open(out, "w"))


V10.cross_try = cross_try_paired
if __name__ == "__main__":
    main()
