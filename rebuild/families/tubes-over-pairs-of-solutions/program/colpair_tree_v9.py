"""As version 8, with an optional way point between the start value and the centre of the rectangle."""
#!/usr/bin/env python3
import json
import os
import sys
import time
from fractions import Fraction
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v8 as V8  # noqa: E402
V2 = V8.V2
FD, V3, P7 = V2.FD, V2.V3, V2.P7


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
    via = os.environ.get("COL_START_VIA")   # v9: route the start continuation through an intermediate point
    if via and z0 is not None:
        vx, vy = [float(Fraction(v)) for v in via.split(",")]
        zv = V2.continue_root(z0, (xc, yc), (vx, vy))
        z = V2.continue_root(zv, (vx, vy), (tx, ty)) if zv is not None else None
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
    st["start_via"] = via or ""
    summary = dict(cid=cid, kgen=kgen, eps=sys.argv[3], box=[str(x2lo), str(x2hi), str(x3lo), str(x3hi)],
                   rtriv=V3.RTRIV, **{k: v for k, v in st.items() if k != "dead"}, ndead=len(st["dead"]), dead=st["dead"][:10])
    print(json.dumps(summary))
    json.dump(dict(summary=summary, tree=tree), open(out, "w"))


if __name__ == "__main__":
    main()
