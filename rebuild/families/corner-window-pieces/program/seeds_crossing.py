"""seeds_crossing.py IN OUT: adds the start values of the crossing families XL, XLV, XC (FAMS1, FAMS2, ROOTS) to a file of start values:
exact limits at MU = 0, then continuation in MU with 60 digits."""
import os
import sys
import json
os.environ.setdefault("DPS", "60")
LAB = os.environ.get("LAB", "MP")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import mpmath as mp
L2, L3 = {"MM": (-1, -1), "PM": (1, -1), "MP": (-1, 1)}[LAB]
os.environ["XBASE"] = "T" if LAB == "MP" else "W"
os.environ["VSCT"] = "1" if LAB == "MP" else "0"
os.environ["VSCT_S2"] = str(L2)
import crossing as SX
mp.mp.dps = int(os.environ["DPS"])
OFF = {"XLT": 200, "XLVT": 200, "XCT": 206, "XL": 212, "XLV": 212, "XC": 218}


def fam_s2(f):
    return L2 if f in ("XLT", "XLVT", "XCT") else -L2


def cont(kind, s2, muc, thc, p3c, root, j, c):
    z, mprev = SX.seed(kind, s2, root, j, c, p3c), mp.mpf(0)
    nst = max(4, int(muc / mp.mpf(os.environ.get("MUSTEP0", "0.02"))) + 1)
    steps, k = [muc * mp.mpf(i) / nst for i in range(1, nst + 1)], 0
    while k < len(steps):
        mv = steps[k]
        zz = SX.newton(kind, s2, mv, thc, p3c, z)
        if zz is None:
            if mv - mprev < mp.mpf(10) ** -6:
                return None
            steps.insert(k, (mprev + mv) / 2)
            continue
        z, mprev, k = zz, mv, k + 1
    return z


def main():
    S = json.load(open(sys.argv[1]))
    fbr = {r: [x for x in os.environ.get("FAMS%d" % r, "").split(",") if x] for r in (1, 2)}
    roots = [r for r in (int(x) for x in os.environ.get("ROOTS", "1,2").split(",")) if fbr[r]]
    muc, thc, tc = mp.mpf(S["mu"]), mp.mpf(S["th"]), mp.mpf(S["t"])
    p3c = tc if LAB == "MP" else tc / muc ** 6
    new, fails = [], 0
    for ri in roots:
        for f in fbr[ri]:
            kind = "C" if f in ("XC", "XCT") else "L"
            for j in range(3):
                for c in range(2):
                    z = cont(kind, fam_s2(f), muc, thc, p3c, ri, j, c)
                    if z is None:
                        fails += 1
                        continue
                    z = list(z)
                    if kind == "L":
                        z = z + [1 / z[5]]
                    if f in ("XLV", "XLVT"):
                        z = z + [1 / mp.sqrt(z[4])]
                    new.append(dict(fam=f, cls=OFF[f] + 2 * j + c, root=ri, z=[[float(mp.re(v)), float(mp.im(v))] for v in z]))
    json.dump(dict(S, seeds=S["seeds"] + new), open(sys.argv[2], "w"))
    print("start values of the crossing families", len(new), "not found", fails, flush=True)


if __name__ == "__main__":
    main()
