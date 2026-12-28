"""Follows the solutions from one point to the middle of a box, by small steps with Newton's method. Run as a program of its own."""
import json
import os
import sys
import numpy as np
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import npa_tm2_gen_jit_v1 as GM


def main():
    gp, sp, box, out = sys.argv[1:5]
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 32
    maxjump = float(os.environ.get("MAXJUMP", "0.25"))
    TR = json.load(open(gp))
    k, n = TR["k"], TR["n"]
    lo, hi = GM.parse_box(box)
    assert len(lo) == k, ("box dimension", len(lo), k)
    pc = np.array([float((lo[t] + hi[t]) / 2) for t in range(k)])
    S = json.load(open(sp))
    only = os.environ.get("ONLY")
    only = set(only.split(",")) if only else None
    H = {}
    kinds = {}
    for key, spec in TR["kinds"].items():
        if only is None or key in only:
            kinds[key] = GM.Kind(spec, k, n, H)
    res, nok, nfail = [], 0, 0
    for s in S["seeds"]:
        key = s["key"]
        if key not in kinds:
            continue
        K = kinds[key]
        p0 = [float(Fraction(x)) if isinstance(x, str) and "/" in x else float(x) for x in s["pt"]]
        if len(p0) == k - 1:
            p0 = p0 + [p0[1] ** -4]
        assert len(p0) == k, ("seed point dimension", key, s["idx"], len(p0), k)
        p0 = np.array(p0)
        z = np.array([complex(float(a), float(b)) for a, b in s["zeta"]])
        z, ok = K.newton(p0, z)
        t, dt, nst, mx = 0.0, 1.0 / steps, 0, 0.0
        while ok and t < 1.0 - 1e-15:
            d = min(dt, 1.0 - t)
            zn, c = K.newton(p0 + (t + d) * (pc - p0), z)
            jump = float(np.max(np.abs(zn - z))) if c else float("inf")
            if c and jump <= maxjump * max(1.0, float(np.max(np.abs(z)))):
                z, t, nst, mx = zn, t + d, nst + 1, max(mx, jump)
                dt = min(dt * 1.5, 1.0 / steps)
            else:
                dt = d / 2
                if dt < 1.0 / (steps * 4096):
                    ok = False
        r = dict(s)
        r["walk"] = [nst, mx, bool(ok)]
        if ok:
            r["zeta"] = [[repr(float(v.real)), repr(float(v.imag))] for v in z]
            r["pt"] = [repr(float(x)) for x in pc]
            nok += 1
        else:
            nfail += 1
        res.append(r)
    S2 = dict(S)
    S2["seeds"] = res
    S2["walk"] = {"box": box, "steps": steps, "ok": nok, "fail": nfail, "tool": "npa_seedwalk_v1"}
    with open(out + ".tmp", "w") as fh:
        json.dump(S2, fh)
    os.replace(out + ".tmp", out)
    print("WALK %d seeds ok %d fail %d -> %s" % (len(res), nok, nfail, out), flush=True)


if __name__ == "__main__":
    main()
