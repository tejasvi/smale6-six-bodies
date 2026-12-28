"""Printing of single tiles as Lean text (helper functions)."""
#!/usr/bin/env python3
import json
import os
import sys


def c80(c):
    return "{ re := %d, im := %d }" % (c[0], c[1])


def tm3(p):
    co, e = p
    return "{ " + ", ".join("a%d := %s" % (k, c80(co[k])) for k in range(10)) + ", e := %d }" % e


def tm2(p):
    co, e = p
    return "{ " + ", ".join("a%d := %s" % (k, c80(co[k])) for k in range(6)) + ", e := %d }" % e


def lin2(t):
    return "{ a0 := %s, a1 := %s, a2 := %s }" % (c80(t[0]), c80(t[1]), c80(t[2]))


def row(r):
    return "{ " + ", ".join("r%d := %s" % (j, lin2(r[j])) for j in range(7)) + " }"


def tilecert(t):
    z = "{ " + ", ".join("z%d := %s" % (k, tm3(t["zCub"][k])) for k in range(7)) + " }"
    ys = ",\n  ".join("Y%d := %s" % (i, row(t["Y"][i])) for i in range(7))
    scs = ", ".join("sc%d := %d" % (k, t["sc"][k]) for k in range(7))
    return ("{ x2c := %d, hw2 := %d, x3c := %d, hw3 := %d,\n  zCub := %s,\n  %s,\n  rCert := %d, rTube := %d,\n  %s, killKind := 6 }"
            % (t["x2c"], t["hw2"], t["x3c"], t["hw3"], z, ys, t["rCert"], t["rTube"], scs))


def pairleaf(name_t, t):
    cvs = ", ".join("cv%d := %s" % (k + 2, tm2(t["cv"][k])) for k in range(5))
    return "{ T := %s, near := %s, %s }" % (name_t, "true" if t["near"] else "false", cvs)


def leaves(nd, acc):
    if nd["type"] == "leaf":
        acc.append(nd["tile"])
    else:
        for k in ("left", "right", "bot", "top"):
            if k in nd:
                leaves(nd[k], acc)
    return acc


def eps_args(eps):
    return " ".join(("1" if ch == "+" else "(-1)") for ch in eps)


def main():
    mode = sys.argv[1]
    if mode == "canary":
        js, outdir, mod, ks = sys.argv[2], sys.argv[3], sys.argv[4], [int(v) for v in sys.argv[5].split(",")]
        d = json.load(open(js))
        S, tree = d["summary"], d["tree"]
        L = leaves(tree, [])
        ea = eps_args(S["eps"])
        r = S["rtriv"]
        out = ["import HpG354T.PairCheckV1", "", "set_option maxHeartbeats 400000", "", "namespace HpG354T.%s" % mod,
               "open HpureTM3ProtoV3 HpureTM5ResV2 HpureTM5R3V2 HpG354T.ModeCCheckV1 HpG354T.FdefCheckV1 HpG354T.PairCheckV1", ""]
        for k in ks:
            t = L[k]
            out.append("def t%d : TileCert :=\n%s\n" % (k, tilecert(t)))
            out.append("def l%d : PairLeaf := %s\n" % (k, pairleaf("t%d" % k, t)))
            out.append("theorem l%d_ok : checkPairLeaf %s %d l%d = true := by decide +kernel\n" % (k, ea, r, k))
        for k in ks:
            out.append("#print axioms HpG354T.%s.l%d_ok" % (mod, k))
        out.append("\nend HpG354T.%s" % mod)
        os.makedirs(outdir, exist_ok=True)
        p = os.path.join(outdir, mod + ".lean")
        open(p, "w").write("\n".join(out) + "\n")
        print("wrote", p, "leaves", ks, "of", len(L), "near flags", [L[k]["near"] for k in ks])


if __name__ == "__main__":
    main()
