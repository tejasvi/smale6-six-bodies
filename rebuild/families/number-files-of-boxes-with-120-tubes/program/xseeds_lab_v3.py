"""start points for the classes that belong to a third solution of the limit equation, with sixty digits: the ones that run off and the ones that cross"""
import os
import sys
import json
import time
os.environ.setdefault("DPS", "60")
LAB = os.environ.get("LAB", "MP")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from fractions import Fraction as Fr
L2, L3 = {"MM": (-1, -1), "PM": (1, -1), "MP": (-1, 1)}[LAB]
os.environ["XBASE"] = "T" if LAB == "MP" else "W"
os.environ["VSCT"] = "1" if LAB == "MP" else "0"
os.environ["VSCT_S2"] = str(L2)
import sxl_label_test_v1 as SX
mp.mp.dps = int(os.environ["DPS"])
KDIR = os.environ.get("KDIR", "")
OFF = {"XLT": 200, "XLVT": 200, "XCT": 206, "XL": 212, "XLV": 212, "XC": 218}
VER = {"XL": "x2", "XLT": "x2", "XLV": "x3", "XLVT": "x3", "XC": "x4", "XCT": "x4"}


def fam_s2(f):
    return L2 if f in ("XLT", "XLVT", "XCT") else -L2


def tree_eval(e, env):
    k = next(iter(e))
    a = e[k]
    if k == "cst":
        return mp.mpc(a[0], a[1]) / mp.mpf(2) ** 80
    if k == "var":
        return env[a]
    if k == "pw":
        return tree_eval(a[0], env) ** a[1]
    if k == "neg":
        return -tree_eval(a[0], env)
    x, y = tree_eval(a[0], env), tree_eval(a[1], env)
    return x + y if k == "add" else (x - y if k == "sub" else x * y)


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
    basep, outp = sys.argv[1], sys.argv[2]
    fams = [x for x in (sys.argv[3] if len(sys.argv) > 3 else "").split(",") if x]
    S = json.load(open(basep))
    roots = [int(x) for x in os.environ.get("ROOTS", "1,2").split(",")]
    fbr = {r: [x for x in os.environ.get("FAMS%d" % r, ",".join(fams)).split(",") if x] for r in (1, 2)}
    roots = [r for r in roots if fbr[r]]
    allf = sorted(set(f for r in roots for f in fbr[r]))
    for f in allf:
        if f in ("XLT", "XLVT", "XCT"):
            assert LAB == "MP", f
    drop = set(tuple(int(v) for v in x.split(":")) for x in os.environ.get("DROP", "").split(",") if x.strip())
    muc, thc, tc = mp.mpf(S["mu"]), mp.mpf(S["th"]), mp.mpf(S["t"])
    p3c = tc if LAB == "MP" else tc / muc ** 6
    tb = os.environ.get("TBASE", "T")
    lsfx = "" if LAB == "MM" else "_" + LAB
    def tfile(f):
        if tb.startswith("MAP:"):
            kdm = ""
            cands = [os.path.join(kdm, "MMBANDX_%s_trees_m2%s%s%s.json" % (f, k7, tb[4:], lsfx)) for k7 in ("k7g", "k7", "ng", "")]
        else:
            cands = [os.path.join(KDIR, "MMBANDX_%s_trees_%s%s%s%s.json" % (f, VER[f], k7, tb, lsfx)) for k7 in ("k7g", "k7", "ng", "n", "")]
        for c in cands:
            if os.path.exists(c):
                return c
        raise FileNotFoundError(cands)
    if tb.startswith("MAP:"):
        pins = []
        for x in os.environ["PINC"].split(","):
            fq = Fr(x)
            pins.append(mp.mpf(fq.numerator) / fq.denominator)
    else:
        pins = {"T": [muc, thc, tc], "W": [muc, thc, tc / muc ** 6]}[tb]
    tfiles = {}
    trees = {}
    out = dict(S)
    out["seeds"] = [s for s in S["seeds"] if (int(s["root"]), int(s["cls"])) not in drop] if os.environ.get("KEEPBASE", "1") == "1" else []
    t0 = time.time()
    stats, new = [], []
    for ri in roots:
        U2 = mp.mpc(*S["roots"][str(ri)]["U2"])
        bb = mp.mpc(*S["roots"][str(ri)]["b"]) if "b" in S["roots"][str(ri)] else None
        for f in fbr[ri]:
            kind = "C" if f in ("XC", "XCT") else "L"
            s2 = fam_s2(f)
            for j in range(3):
                for c in range(2):
                    z = cont(kind, s2, muc, thc, p3c, ri, j, c)
                    rec = dict(fam=f, root=ri, j=j, c=c)
                    if z is None:
                        rec["fail"] = 1
                        stats.append(rec)
                        continue
                    z = list(z)
                    if kind == "L":
                        z = z + [1 / z[5]]
                    if f in ("XLV", "XLVT"):
                        z = z + [1 / mp.sqrt(z[4])]
                    env = {0: pins[0], 1: pins[1], 2: pins[2]}
                    for k, v in enumerate(z):
                        env[3 + k] = mp.mpc(v)
                    rmax = 0.0
                    rec.update(dU2=float(abs(z[0] - U2) / abs(U2)), db=float(abs(z[1] - bb) / abs(bb)) if bb is not None else None,
                               rowmax=float(rmax))
                    stats.append(rec)
                    new.append(dict(fam=f, cls=OFF[f] + 2 * j + c, root=ri, z=[[float(mp.re(v)), float(mp.im(v))] for v in z]))
    out["seeds"] = out["seeds"] + new
    cnt = dict(out.get("counts") or {})
    for s in new:
        key = "%s%s" % (s["root"], s["fam"])
        cnt[key] = cnt.get(key, 0) + 1
    out["counts"] = cnt
    nfail = sum(1 for r in stats if r.get("fail"))
    worst = dict(dU2=max([r["dU2"] for r in stats if "dU2" in r] or [0.0]), rowmax=max([r["rowmax"] for r in stats if "rowmax" in r] or [0.0]))
    out["xseeds"] = dict(script="xseeds_lab_v3.py", lab=LAB, base_seeds=basep, families={str(r): fbr[r] for r in roots}, roots=roots,
                         xbase=tb, trees={f: os.path.basename(v) for f, v in tfiles.items()}, dropped=sorted(drop), nnew=len(new), nfail=nfail, worst=worst, secs=time.time() - t0)
    json.dump(out, open(outp, "w"))
    print("xseeds_lab %s %s %s: +%d seeds (%s), fails %d, worst |z0 - U2| rel %.1e, worst row %.1e, dropped %d, %.1fs" % (
        LAB, tb, os.path.basename(outp), len(new), ",".join(allf), nfail, worst["dU2"], worst["rowmax"], len(drop), time.time() - t0), flush=True)
    for r in stats:
        if r.get("fail") or r.get("dU2", 0) > 1e-6 or r.get("rowmax", 0) > 1e-8:
            print("  FLAG", json.dumps(r), flush=True)


if __name__ == "__main__":
    main()
