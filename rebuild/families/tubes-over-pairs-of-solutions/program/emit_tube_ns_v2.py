"""Prints the Lean file Tube of one certificate: the theorem tube_ok."""
#!/usr/bin/env python3
import os
import sys
NSP = os.environ.get("PAIR_NS", "HpG354TP")


def eps_args(eps):
    return " ".join(("1" if ch == "+" else "(-1)") for ch in eps)


def main():
    man, root = sys.argv[1], sys.argv[2]
    for ln in open(man):
        f = ln.rstrip("\n").split("\t")
        if f[0] == "pfx" or len(f) < 9:
            continue
        if set(f[3]) <= set('+-'):
            pfx, cell, kg, eps, r, xLo, xHi, yLo, yHi = f[:9]
            cid = 'see eps'
        else:
            pfx, cell, kg, cid, eps, r, xLo, xHi, yLo, yHi = f[:10]
        ns = "%s.%s" % (NSP, pfx)
        ea = eps_args(eps)
        box = "%s %s %s %s" % (xLo, xHi, yLo, yHi)
        tree_p = os.path.join(root, NSP, pfx, "Tree.lean")
        xmode = os.path.exists(tree_p) and "pairCertX_of_ptree" in open(tree_p).read()
        imp2 = "import FJCROSS.PairCrossSoundV1" if xmode else "import HpG354T.PairTransitV1"
        proof = ("  FJCROSS.PairCrossSoundV1.pairCertX_validTubeIS4 %s.Tree.cert_ok" % ns) if xmode else ("  HpG354T.PairTransitV1.pairCert_validTubeIS4 %s.Tree.cert_ok" % ns)
        txt = "\n".join([
            "import %s.Tree" % ns, imp2, "",
            "namespace %s.Tube" % ns, "",
            "/-- Giant354 cell %s: collinear crossing pair tube (genuine root %s, collinear root %s, signs %s), box / 2^80 = [%s, %s] x [%s, %s]. -/"
            % (cell, kg, cid, eps, xLo, xHi, yLo, yHi),
            "theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 %s (HpG354T.PairSoundV1.pairTube %s %s (%s.Tree.tree.toST %s.L.Ls) %s) :=" % (box, ea, r, ns, ns, box),
            proof, "",
            "end %s.Tube" % ns, "",
            "#print axioms %s.Tube.tube_ok" % ns, ""])
        d = os.path.join(root, NSP, pfx)
        os.makedirs(d, exist_ok=True)
        p = os.path.join(d, "Tube.lean")
        if not (os.path.exists(p) and open(p).read() == txt):
            open(p, "w").write(txt)
        print("%s.Tube %s" % (ns, p))


if __name__ == "__main__":
    main()
