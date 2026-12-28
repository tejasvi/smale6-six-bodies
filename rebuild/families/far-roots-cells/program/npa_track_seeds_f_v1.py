"""Follows the 120 roots from the nearest of sixteen start points to the middle of the cell, by small steps with Newton's method."""
import os, sys, json
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from fractions import Fraction
import npa_tm2_gen_v1 as G

FAMB = ("PFdP", "PFdM")
TGT = {"A": (.6, .944, .737), "B": (.6, .944, .928), "C": (.7, .944, .737), "D": (.7, .944, .928), "E": (.6, .861, .737),
       "F": (.6, .861, .928), "G": (.7, .861, .737), "H": (.7, .861, .928), "I": (.8, .944, .737), "J": (.8, .944, .928),
       "K": (.9, .944, .737), "L": (.9, .944, .928), "M": (.8, .861, .737), "N": (.8, .861, .928), "O": (.9, .861, .737),
       "P": (.9, .861, .928)}


def box(s):
    lo, hi = [], []
    for part in s.split(","):
        a, b = part.split(":")
        lo.append(Fraction(a)); hi.append(Fraction(b))
    return [float((a + b) / 2) for a, b in zip(lo, hi)]


def track(K, p0, p1, z, nstep):
    p0 = np.array(p0, dtype=float); p1 = np.array(p1, dtype=float)
    lam, dl, steps, mx = 0.0, 1.0 / nstep, 0, 0.0
    while lam < 1.0 - 1e-15:
        d = min(dl, 1.0 - lam)
        ok = False
        for _ in range(12):
            p = p0 + (p1 - p0) * (lam + d)
            z1, conv = K.newton(p, z, 30)
            if conv and np.all(np.isfinite(z1)):
                st = float(np.max(np.abs(z1 - z)))
                scale = max(1.0, float(np.max(np.abs(z))))
                if st <= 0.25 * scale or d < 1e-4:
                    ok = True
                    break
            d /= 2
        if not ok:
            return z, False, steps, mx
        mx = max(mx, float(np.max(np.abs(z1 - z))))
        z, lam, steps = z1, lam + d, steps + 1
        dl = min(1.0 / nstep, 2 * d)
    return z, True, steps, mx


def main():
    gen, sdir, slot, boxa, boxb, outa, outb = sys.argv[1:8]
    nstep = int(sys.argv[8]) if len(sys.argv) > 8 else 32
    TR = json.load(open(gen))
    k3, n = int(TR["k"]), int(TR["n"])
    pcA, pcB = box(boxa), box(boxb)
    wc = pcA[0] ** (1.0 / 6)
    qc = pcA[1] ** (1.0 / 3)
    tc = pcA[2]
    best = None
    for L, (w, q, t) in TGT.items():
        d = abs(wc - w) / .1 + abs(qc - q) / .083 + abs(tc - t) / .19
        if best is None or d < best[0]:
            best = (d, L)
    sf = os.path.join(sdir, "sF_%s_%s.json" % (slot, best[1]))
    S = json.load(open(sf))
    H = {}
    kinds = {}
    outs = {"A": [], "B": []}
    nok = {"A": 0, "B": 0}
    fin = {}
    for s in S["seeds"]:
        key = s["key"]
        fam = "B" if key in FAMB else "A"
        if key not in kinds:
            kinds[key] = G.Kind({"rows": TR["kinds"][key]["rows"], "kills": {}, "ex": ["var", 3], "ey": ["var", 4]}, k3, n, H)
        z = np.array([complex(float(a), float(b)) for a, b in s["zeta"]])
        p0 = [float(x) for x in s["pt"]]
        p1 = pcA if fam == "A" else pcB
        z1, ok, steps, mx = track(kinds[key], p0, p1, z, nstep)
        nok[fam] += ok
        fin.setdefault(key, []).append(z1)
        outs[fam].append({"idx": s["idx"], "key": key, "name4": s.get("name4"),
                          "zeta": [[repr(float(c.real)), repr(float(c.imag))] for c in z1], "pt": [repr(x) for x in p1],
                          "track_ok": bool(ok), "steps": steps, "max_step": mx, "seedfile": os.path.basename(sf)})
    dmin = {}
    for key, zs in fin.items():
        m = None
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                d = float(np.max(np.abs(zs[i] - zs[j])))
                m = d if m is None or d < m else m
        dmin[key] = m
    json.dump({"tool": "npa_track_seeds_f_v1", "seedfile": sf, "box": boxa, "seeds": outs["A"]}, open(outa, "w"))
    json.dump({"tool": "npa_track_seeds_f_v1", "seedfile": sf, "box": boxb, "seeds": outs["B"]}, open(outb, "w"))
    dup = sum(1 for v in dmin.values() if v is not None and v < 1e-6)
    print("TRACK seedfile %s ok A %d / %d B %d / %d dupkeys %d dmin %s" % (
        os.path.basename(sf), nok["A"], len(outs["A"]), nok["B"], len(outs["B"]), dup,
        ",".join("%s:%.3g" % (k, v if v is not None else -1) for k, v in sorted(dmin.items()))))


if __name__ == '__main__':
    main()
