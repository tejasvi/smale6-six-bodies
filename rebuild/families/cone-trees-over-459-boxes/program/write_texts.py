"""write_texts.py BOXES.tsv OUT BOX [BOX ..] | ALL
One box [a, b] x [c, d] of (x2, x3) lies in the band x2 in [a, b], t = x3 - x2 in [c - b, d - a]. One tree of cones over this band shows
that no solution of the kind E3 lies there. The tree is cut into pieces of at most six leaves, one Lean file each (H2E3O_<box>_s<nnn>),
and H2E3O_<box> puts them together to the theorem noE3 on the box."""
import os
import pathlib
import sys
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cone_trees as EP

TSV, OUT, CAP = sys.argv[1], pathlib.Path(sys.argv[2]), 6
WANT = sys.argv[3:]
OUT.mkdir(parents=True, exist_ok=True)
E3 = [c for c in EP.CONES if c[0] == "e3"][0]
rows = [l.rstrip("\n").split("\t") for l in open(TSV) if not l.startswith("#")]
if WANT != ["ALL"]:
    rows = [r for r in rows if r[1] in WANT]
    if len(rows) != len(set(WANT)):
        sys.exit("no such box: %s" % " ".join(sorted(set(WANT) - {r[1] for r in rows})))


def one(r):
    leaf = r[1]
    a, b, c, d = (Fr(x) for x in r[2:6])
    xLo, xHi = EP.frac_to_i80(a), EP.frac_to_i80(b)
    tLo, tHi = EP.frac_to_i80(c - b), EP.frac_to_i80(d - a)
    assert xLo == a * EP.SC and xHi == b * EP.SC and tLo == (c - b) * EP.SC and tHi == (d - a) * EP.SC, leaf
    tr = None
    for budget, depth in ((1200, 14), (8000, 18), (30000, 22)):
        tr, cnt = EP.solve_par_tree("e3", E3[1], xLo, xHi, tLo, tHi, max_depth=depth, budget=budget)
        if tr is not None:
            break
    if tr is None:
        sys.exit("no tree for the box %s" % leaf)
    ty, chk = E3[2], E3[3]
    subs = []
    skel = EP.split_subtrees(tr, xLo, xHi, tLo, tHi, CAP, subs)
    PFX = "H2E3O_%s" % leaf
    shards, where, cur = [], {}, {"lines": [], "n": 0, "names": []}

    def flush():
        if not cur["lines"]:
            return
        m = "%s_s%03d" % (PFX, len(shards)); shards.append(m)
        head = ["import HpureHRParDefs_v1", "", "set_option Elab.async false", "", "noncomputable section", "",
                "namespace %s" % m, "open L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1", ""]
        (OUT / ("%s.lean" % m)).write_text("\n".join(head + cur["lines"] + ["end %s" % m]) + "\n", encoding="utf-8")
        for nm in cur["names"]:
            where[nm] = m
        cur["lines"] = []; cur["n"] = 0; cur["names"] = []

    for sid, (sub, sx0, sx1, st0, st1, sn) in enumerate(subs):
        if cur["lines"] and cur["n"] + sn > CAP:
            flush()
        nm = "e3_%d" % sid
        body = []
        expr = EP.emit_flat_tree(body, "s_" + nm, "e3", ty, sub, [0])
        cur["lines"] += [ln.replace("def ", "noncomputable def ", 1) if ln.startswith("def ") else ln for ln in body]
        cur["lines"].append("noncomputable def tr_%s : HRParTree %s := %s" % (nm, ty, expr))
        cur["lines"].append("theorem tr_%s_ok : tr_%s.checkCover %s (%d) (%d) (%d) (%d) = true := by decide +kernel" % (nm, nm, chk, sx0, sx1, st0, st1))
        cur["lines"].append("")
        cur["n"] += sn
        cur["names"].append(nm)
    flush()

    def stitch(sk):
        if sk["type"] == "sub":
            nm = "e3_%d" % sk["sid"]; m = where[nm]
            return ("%s.tr_%s" % (m, nm), "%s.tr_%s_ok" % (m, nm))
        if sk["type"] == "splitX":
            dL, pL = stitch(sk["left"]); dR, pR = stitch(sk["right"])
            return ("(HRParTree.splitX (%d) %s %s)" % (sk["xMid"], dL, dR),
                    "(hrParCover_splitX (by decide) (by decide) %s %s)" % (pL, pR))
        dB, pB = stitch(sk["bot"]); dU, pU = stitch(sk["top"])
        return ("(HRParTree.splitT (%d) %s %s)" % (sk["tMid"], dB, dU),
                "(hrParCover_splitT (by decide) (by decide) %s %s)" % (pB, pU))

    dexp, pexp = stitch(skel)
    L = ["import H2E2MixHRV1"] + ["import %s" % m for m in shards] + ["", "set_option autoImplicit false", "set_option Elab.async false", "",
         "noncomputable section", "", "namespace %s" % PFX, "",
         "open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3SoundV3 HpureHRParDefsV1 HpureHRParSoundV1 HpureHRProjLimitV1",
         "open private hrParTree_checkCover_sound from HpureHRParSound_v1", "",
         "/-! %s (hpH2, gen_e3open_v1): NoE3 on l094port's e3-open leaf %s (cell %s) = [%s, %s] x [%s, %s] from one E3U cone tree" % (PFX, leaf, r[0], a, b, c, d),
         "on the band x in [%s, %s], x3 - x2 in [%s, %s]. -/" % (a, b, c - b, d - a), "",
         "noncomputable def tree : HRParTree %s := %s" % (ty, dexp), "",
         "theorem tree_ok : tree.checkCover %s (%d) (%d) (%d) (%d) = true :=" % (chk, xLo, xHi, tLo, tHi),
         "  %s" % pexp, "",
         "/-- **NoE3 on the leaf box** -/",
         "theorem noE3 : ∀ x ∈ Set.Icc (%s : ℝ) (%s : ℝ), ∀ y ∈ Set.Icc (%s : ℝ) (%s : ℝ), NoE3 x y := by" % (a, b, c, d),
         "  intro x hx y hy",
         "  have hsc : HpureTM3SoundV3.scR = (%d : ℝ) := by simp only [HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num" % EP.SC,
         "  have key := hrParTree_checkCover_sound (P := fun x t => NoE3 x (x + t))",
         "    (fun x2c hw2 tc hwt w _ _ hc u v hu hv => checkE3UPar_sound x2c hw2 tc hwt w hc u v hu hv)",
         "    tree (%d) (%d) (%d) (%d) tree_ok x (y - x)" % (xLo, xHi, tLo, tHi),
         "    (by rw [hsc, Set.mem_Icc]; constructor <;> push_cast <;> linarith [hx.1, hx.2])",
         "    (by rw [hsc, Set.mem_Icc]; constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2])",
         "  have e : x + (y - x) = y := by ring",
         "  rw [e] at key",
         "  exact key", "",
         "end %s" % PFX, "", "#print axioms %s.noE3" % PFX, ""]
    (OUT / ("%s.lean" % PFX)).write_text("\n".join(L), encoding="utf-8")
    print("%s: %d leaves of the tree, %d files" % (PFX, cnt, len(shards) + 1), flush=True)


for r in rows:
    one(r)
