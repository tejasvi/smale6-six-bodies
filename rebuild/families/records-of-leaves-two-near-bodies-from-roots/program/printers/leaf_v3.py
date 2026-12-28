"""leaf_v3.py: the files of one leaf, for the near leaves with whole boxes for the charts B and X.
X: a leaf as leaves.py reads it from the tables. -> {name of the file: text}"""

GROUP = {"L": 0, "B": 1, "X": 2}
HDR = "set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option Elab.async false\n"
OPENS = "open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.GK HAL1.LP1 HRA1.RA HRA1.PPN1 HRA1.LP1C\n"


def I(x):
    v = int(x)
    return ".ofNat %d" % v if v >= 0 else ".negSucc %d" % (-v - 1)


def L1(xs):
    return "[" + ", ".join(I(x) for x in xs) + "]"


def L2(xss):
    return "[" + ", ".join(L1(r) for r in xss) + "]"


def recd(r, *_):
    return r["text"]


def listblocks(name, items, typ):
    blocks = ["[" + ", ".join(items[b:b + 12]) + "]" for b in range(0, len(items), 12)]
    return "def %s : List %s := " % (name, typ) + " ++ (".join(blocks) + ")" * (len(blocks) - 1)


def files(X):
    mod, src, recs, U, pf, pad, c = X.mod, X.src, X.recs, X.U, 12, 0, 1
    R = nc = RR = len(recs)
    subs, boxes = X.subs, X.boxes
    ns = "HRA1C.%s" % mod
    files = {}
    # leaf data
    d = ["import HRA1.PPN1UV1", "import HRA1.PairLeafV1", "", HDR,
         "/-! # %s (hpAL1RA1 emit_leaf_v3): %d records of %s (+ %d pad) and the u-disc -/" % (ns, R, src, pad),
         "", "namespace %s" % ns, "", OPENS, "noncomputable section", "",
         "def code : Fin 3 → Fin 3 := fun a => [0, 2, 1].getD a.val 0"]
    grp = [GROUP[r["chart"]] for r in recs] + [GROUP[recs[0]["chart"]]] * pad
    d.append(listblocks("groupL", [str(g) for g in grp], "(Fin 3)"))
    d.append("def groupOf : Nat → Fin 3 := fun r => groupL.getD r 0")
    kcs = X.kc
    d.append(listblocks("kcLL", [str(k) for k in kcs], "Nat"))
    d.append("def kcL : Nat → Nat := fun r => kcLL.getD r 0")
    subs_l = [str(int(r.get("sub", 0))) for r in recs]
    d.append(listblocks("subLL", subs_l, "Nat"))
    d.append("def subOf : Nat → Nat := fun r => subLL.getD r 0")
    d.append("def cenU : Nat → Int := fun t => %s.getD t 0" % L1(U["pc"]))
    d.append("def widU : Nat → Int := fun t => %s.getD t 0" % L1(U["h"]))
    d.append("")
    for i, r in enumerate(recs):
        d.append("def d%d : RecD := %s" % (i, recd(r, r["n"])))
    d.append("def udat : RecD := %s" % recd(U, 2))
    names = ["d%d" % i for i in range(R)] + ["d0"] * pad
    d.append(listblocks("leafL", names, "RecD"))
    d.append("def leafD : Nat → RecD := fun r => leafL.getD r d0")
    d.append("/-- records of different sub-boxes of the same chart B or X never meet in a piece -/")
    d.append("def compat (r r' : Nat) : Bool := !(decide (groupOf r = groupOf r') && decide (groupOf r ≠ 0) && decide (subOf r ≠ subOf r'))")
    d.append("/-- the pair check of records r, r' -/")
    d.append("def pairL (r r' : Nat) : Bool := pairOK (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkTU (code (groupOf r')) (leafD r')).toKDataA (decide (groupOf r = groupOf r')) (chartComm (code (groupOf r)) (code (groupOf r'))) 8 sgF")
    d += ["", "end", "", "end %s" % ns, ""]
    files["%sData.lean" % mod] = "\n".join(d)
    rec_of = "(mkTU (code (groupOf r)) (leafD r))"
    def at(e, j):
        return e.replace("r", "(%d * %d + t)" % (c, j))
    # per-record checks, one declaration each (c = 1), pf records per file
    nf = (R + pf - 1) // pf
    for fi in range(nf):
        rs = range(fi * pf, min(R, (fi + 1) * pf))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckT%d : (mkTU (code (groupOf %d)) (leafD %d)).kcheckT = true := by" % (r, r, r), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkT%d.lean" % (mod, fi)] = "\n".join(f)
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckP%d : (mkTU (code (groupOf %d)) (leafD %d)).posT ((kindsU (code (groupOf %d))).kill (kcL %d)) = true := by"
                  % (r, r, r, r, r), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkP%d.lean" % (mod, fi)] = "\n".join(f)
    # leaf pair rows (compatible pairs r < r'), pf rows per file
    for fi in range(nf):
        rs = range(fi * pf, min(R, (fi + 1) * pf))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckLP%d : allB %d (fun r' => !decide (%d < r') || !compat %d r' || pairL %d r') = true := by" % (r, R, r, r, r),
                  "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sLPr%d.lean" % (mod, fi)] = "\n".join(f)
    # cheap leaf checks
    f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS,
         "theorem ckU : (mkU udat).kcheckT = true := by", "  decide +kernel", "",
         "theorem ckUs : shapeOK (mkU udat).toKDataA 2 cenU widU = true := by", "  decide +kernel", "",
         "theorem ckIn : allB %d (fun r => boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 0 &&" % R,
         "    boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 1) = true := by", "  decide +kernel", "",
         "theorem ckNz : allB %d (fun r => (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 2 &&" % R,
         "    (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 3) = true := by", "  decide +kernel", "",
         "end %s" % ns, ""]
    files["%sCkB.lean" % mod] = "\n".join(f)
    # leaf facts
    imps = ["import HRA1C.%sCkT%d" % (mod, fi) for fi in range(nf)] + ["import HRA1C.%sCkP%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sLPr%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sCkB" % mod]
    f = imps + ["", HDR, "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    f += ["theorem leafT : ∀ r < %d, (mkTU (code (groupOf r)) (leafD r)).kcheckT = true := fun r hr =>" % R, "  match r, hr with"]
    f += ["  | %d, _ => ckT%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafP : ∀ r < %d, (mkTU (code (groupOf r)) (leafD r)).posT ((kindsU (code (groupOf r))).kill (kcL r)) = true :=" % R,
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true :=" % (R, R),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckLP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafIn : ∀ r < %d, boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 0 = true ∧" % R,
          "    boxInR (mkTU (code (groupOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 1 = true := fun r hr => by",
          "  have e := allB_spec %d _ ckIn r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "theorem leafNz : ∀ r < %d, (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 2 = true ∧" % R,
          "    (mkTU (code (groupOf r)) (leafD r)).toKDataA.nzA 3 = true := fun r hr => by",
          "  have e := allB_spec %d _ ckNz r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "end", "", "end %s" % ns, ""]
    files["%sLeaf.lean" % mod] = "\n".join(f)
    # pieces
    pieces = []
    for b in subs["B"]:
        for x in subs["X"]:
            sel = [i for i, r in enumerate(recs) if (r["chart"] == "L") or (r["chart"] == "B" and int(r.get("sub", 0)) == b)
                   or (r["chart"] == "X" and int(r.get("sub", 0)) == x)]
            sel.sort()
            pm = "%sB%dX%d" % (mod, b, x)
            pieces.append(pm)
            cen = [boxes[("L", 0)][0], boxes[("B", b)][0], boxes[("X", x)][0]]
            wid = [boxes[("L", 0)][1], boxes[("B", b)][1], boxes[("X", x)][1]]
            K = 108
            hd = ["import HRA1C.%sLeaf" % mod, "", HDR, "namespace %s.%s" % (ns, "B%dX%d" % (b, x)), "", OPENS + "open %s" % ns, "",
                  "noncomputable section", "",
                  listblocks("idxL", [str(i) for i in sel], "Nat"),
                  "def idx : Nat → Nat := fun n => idxL.getD n 0",
                  "def tagN : Nat → Fin 3 := fun n => groupOf (idx n)",
                  "def kcN : Nat → Nat := fun n => kcL (idx n)",
                  "def dat : Nat → RecD := fun n => leafD (idx n)",
                  "def cenK : Fin 3 → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % L2(cen),
                  "def widK : Fin 3 → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % L2(wid), "",
                  "theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by" % (K, RR), "  decide +kernel", "",
                  "theorem ckS : allB %d (fun n => shapeOK (mkTU (code (tagN n)) (dat n)).toKDataA 2 (cenK (tagN n)) (widK (tagN n))) = true := by" % K,
                  "  decide +kernel", "",
                  "theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by" % (K, K),
                  "  decide +kernel", "",
                  "theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by" % (K, K),
                  "  decide +kernel", "", "end", "", "end %s.%s" % (ns, "B%dX%d" % (b, x)), ""]
            files["%sDef.lean" % pm] = "\n".join(hd)
            f = ["import HRA1C.%sDef" % pm, "", HDR,
                 "/-! # %s.B%dX%d: the PP N1 record piece (B sub %d, X sub %d) of leaf %s (hpAL1RA1 emit_leaf_v3) -/" % (ns, b, x, b, x, mod),
                 "", "namespace %s.B%dX%d" % (ns, b, x), "", OPENS + "open %s" % ns, "", "noncomputable section", "",
                 "theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := by" % (K, RR),
                 "  have e := allB_spec %d _ ckIdx n hn" % K, "  simpa using e", "",
                 "theorem ckPr_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=" % (K, K),
                 "  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)" % (K, K), "",
                 "/-- **the piece** -/",
                 "def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=",
                 "  piecePPN1UD code cenK widK %d tagN kcN 8 dat udat cenU widU" % K,
                 "    (fun n hn => leafT (idx n) (idx_lt n hn))",
                 "    (fun n hn => allB_spec %d _ ckS n hn) ckU ckUs" % K,
                 "    (fun n hn => leafIn (idx n) (idx_lt n hn))",
                 "    (fun n hn => leafNz (idx n) (idx_lt n hn))",
                 "    (fun n hn => leafP (idx n) (idx_lt n hn))",
                 "    ckPr_all (by norm_num)", "",
                 "example : RGK1.D3G.PieceC (LeadCoreS 1) := piece", "",
                 "end", "", "end %s.B%dX%d" % (ns, b, x), "",
                 "#print axioms %s.B%dX%d.piece" % (ns, b, x), ""]
            files["%s.lean" % pm] = "\n".join(f)
    return files
