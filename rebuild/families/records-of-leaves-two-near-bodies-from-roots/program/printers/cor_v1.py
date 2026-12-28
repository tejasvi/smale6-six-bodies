"""cor_v1.py: the files of one leaf, for the far leaves in the corner (parameters r and mu).
X: a leaf as leaves.py reads it from the tables. -> {name of the file: text}"""
from fractions import Fraction as Fr

FAM = {"FA": 0, "FB": 1, "FC": 2, "FD": 3, "FE": 4, "F6": 5, "F7": 6}
PARAM = {f: "r,mu" for f in FAM}


HDR = "set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option maxRecDepth 200000\nset_option Elab.async false\n"
OPENS = ("open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HAL1.FAR "
         "HRA2.Far HRA2.RA HRA1.RA HRA1.PPN1 HRA1.LP1C\n")
SC = 2 ** 80
NCLS = 108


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


def pmap(param, t):
    return t


def leaf_box(param, t0, t1, m0, m1):
    a, b = pmap(param, t0), pmap(param, t1)
    c = [(a + b) / 2 * SC, (m0 + m1) / 2 * SC]
    w = [(b - a) / 2 * SC, (m1 - m0) / 2 * SC]
    return [int(x) for x in c], [int(x) for x in w]


def files(X):
    mod, src, recs, U, pf = X.mod, X.src, X.recs, X.U, 12
    R, G, gkeys, tbr, mbr = len(recs), len(X.gkeys), X.gkeys, X.tbr, X.mbr
    t0, t1, m0, m1 = tbr[0], tbr[-1], mbr[0], mbr[-1]
    order, sel_of, cells_of = X.cells()
    partial = False
    lbox = {"r,mu": leaf_box("r,mu", t0, t1, m0, m1)}
    # per-group (r, mu) bounds (exact): the group box ends, lo clipped at 0 (rmuBoxOK: 0 <= lo <= hi, lo = 0 or lo <= box lo, box hi <= hi)
    def par_bounds(pc, h):
        bl, bh = int(pc) - int(h), int(pc) + int(h)
        lo = max(Fr(0), Fr(bl, SC)); hi = Fr(bh, SC)
        return lo, hi
    rG = [par_bounds(k[1][0], k[2][0]) for k in gkeys]
    mG = [par_bounds(k[1][1], k[2][1]) for k in gkeys]
    fam_name = {v: k for k, v in FAM.items()}
    ns = "HRA1C.%s" % mod
    files = {}
    FG = "(Fin %d)" % G
    d = ["import HRA2.FarKPieceV1", "import HRA1.PairLeafV1", "", HDR,
         "/-! # %s (hpAL1RA1 emit_cor_v1): %d far-corner records of %s in %d (family, box) groups, and the corner u-disc -/"
         % (ns, R, src, G),
         "", "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    d.append(listblocks("famL", [str(k[0]) for k in gkeys], "(Fin 7)"))
    d.append("def famG : Fin %d → Fin 7 := fun a => famL.getD a.val 0" % G)
    d.append(listblocks("grpL", [str(r["_g"]) for r in recs], FG))
    d.append("def grpOf : Nat → Fin %d := fun r => grpL.getD r 0" % G)
    kcs = X.kc
    d.append(listblocks("kcLL", [str(k) for k in kcs], "Nat"))
    d.append("def kcL : Nat → Nat := fun r => kcLL.getD r 0")
    for nm, key in (("ta", "_ta"), ("tb", "_tbi"), ("ma", "_ma"), ("mb", "_mbi")):
        d.append(listblocks(nm + "LL", [str(r[key]) for r in recs], "Nat"))
        d.append("def %sOf : Nat → Nat := fun r => %sLL.getD r 0" % (nm, nm))
    for nm, src_, ix in (("rlo", rG, 0), ("rhi", rG, 1), ("mlo", mG, 0), ("mhi", mG, 1)):
        d.append(listblocks(nm + "L", ["(%d / %d : ℚ)" % (b_[ix].numerator, b_[ix].denominator) for b_ in src_], "ℚ"))
        d.append("def %sG : Fin %d → ℚ := fun a => %sL.getD a.val 0" % (nm, G, nm))
    d.append("def cenU : Nat → Int := fun t => %s.getD t 0" % L1(U["pc"]))
    d.append("def widU : Nat → Int := fun t => %s.getD t 0" % L1(U["h"]))
    d.append("")
    for i, r in enumerate(recs):
        d.append("def d%d : RecD := %s" % (i, recd(r, 7)))
    d.append("def udat : RecD := %s" % recd(U, 2))
    d.append(listblocks("leafL", ["d%d" % i for i in range(R)], "RecD"))
    d.append("def leafD : Nat → RecD := fun r => leafL.getD r d0")
    d.append("/-- records whose cell-index ranges overlap in r and in mu (only those can meet in a piece) -/")
    d.append("def compat (r r' : Nat) : Bool := decide (max (taOf r) (taOf r') < min (tbOf r) (tbOf r')) &&")
    d.append("  decide (max (maOf r) (maOf r') < min (mbOf r) (mbOf r'))")
    d.append("/-- the pair check of records r, r': same group / commCor, or cross-family (r, mu)-scaled (crossOKK) -/")
    d.append("def pairL (r r' : Nat) : Bool :=")
    d.append("  pairOK (mkTK (famG (grpOf r)) (leafD r)).toKDataA (mkTK (famG (grpOf r')) (leafD r')).toKDataA")
    d.append("      (decide (grpOf r = grpOf r')) (commCor (famG (grpOf r)) (famG (grpOf r'))) 7 sgF ||")
    d.append("    crossOKK (mkTK (famG (grpOf r)) (leafD r)).toKDataA (mkTK (famG (grpOf r')) (leafD r')).toKDataA")
    d.append("      (famG (grpOf r)).val (famG (grpOf r')).val (max (rloG (grpOf r)) (rloG (grpOf r'))) (min (rhiG (grpOf r)) (rhiG (grpOf r')))")
    d.append("      (max (mloG (grpOf r)) (mloG (grpOf r'))) (min (mhiG (grpOf r)) (mhiG (grpOf r')))")
    d += ["", "end", "", "end %s" % ns, ""]
    files["%sData.lean" % mod] = "\n".join(d)
    nf = (R + pf - 1) // pf
    REC = "(mkTK (famG (grpOf %d)) (leafD %d))"
    for fi in range(nf):
        rs = range(fi * pf, min(R, (fi + 1) * pf))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckT%d : %s.kcheckT = true := by" % (r, REC % (r, r)), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkT%d.lean" % (mod, fi)] = "\n".join(f)
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckP%d : %s.posT ((kindsCor (famG (grpOf %d))).kill (kcL %d)) = true := by" % (r, REC % (r, r), r, r),
                  "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkP%d.lean" % (mod, fi)] = "\n".join(f)
    # pair rows: fewer records per module for big leaves (each row checks ~R pairs; 12 x 833 rows ran past 2 h / 24 GB in fk1)
    pfL = max(1, min(pf, 3000 // max(R, 1)))
    nfL = (R + pfL - 1) // pfL
    for fi in range(nfL):
        rs = range(fi * pfL, min(R, (fi + 1) * pfL))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckLP%d : allB %d (fun r' => !decide (%d < r') || !compat %d r' || pairL %d r') = true := by" % (r, R, r, r, r),
                  "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sLPr%d.lean" % (mod, fi)] = "\n".join(f)
    RV = "(mkTK (famG (grpOf r)) (leafD r))"
    f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS,
         "theorem ckU : (mkUK udat).kcheckT = true := by", "  decide +kernel", "",
         "theorem ckUs : shapeOK (mkUK udat).toKDataA 2 cenU widU = true := by", "  decide +kernel", "",
         "theorem ckIn : allB %d (fun r => boxInR %s.toKDataA (mkUK udat).toKDataA 0 &&" % (R, RV),
         "    boxInR %s.toKDataA (mkUK udat).toKDataA 1) = true := by" % RV, "  decide +kernel", "",
         "theorem ckNz : allB %d (fun r => nzE %s.toKDataA (kindsCor (famG (grpOf r))).ex &&" % (R, RV),
         "    nzE %s.toKDataA (kindsCor (famG (grpOf r))).ey) = true := by" % RV, "  decide +kernel", "",
         "end %s" % ns, ""]
    files["%sCkB.lean" % mod] = "\n".join(f)
    imps = ["import HRA1C.%sCkT%d" % (mod, fi) for fi in range(nf)] + ["import HRA1C.%sCkP%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sLPr%d" % (mod, fi) for fi in range(nfL)]
    imps += ["import HRA1C.%sCkB" % mod]
    f = imps + ["", HDR, "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    f += ["theorem leafT : ∀ r < %d, %s.kcheckT = true := fun r hr =>" % (R, RV), "  match r, hr with"]
    f += ["  | %d, _ => ckT%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafP : ∀ r < %d, %s.posT ((kindsCor (famG (grpOf r))).kill (kcL r)) = true :=" % (R, RV),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true :=" % (R, R),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckLP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafIn : ∀ r < %d, boxInR %s.toKDataA (mkUK udat).toKDataA 0 = true ∧" % (R, RV),
          "    boxInR %s.toKDataA (mkUK udat).toKDataA 1 = true := fun r hr => by" % RV,
          "  have e := allB_spec %d _ ckIn r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "theorem leafNz : ∀ r < %d, nzE %s.toKDataA (kindsCor (famG (grpOf r))).ex = true ∧" % (R, RV),
          "    nzE %s.toKDataA (kindsCor (famG (grpOf r))).ey = true := fun r hr => by" % RV,
          "  have e := allB_spec %d _ ckNz r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "end", "", "end %s" % ns, ""]
    files["%sLeaf.lean" % mod] = "\n".join(f)
    pieces, pcells, pidx = [], {}, {}
    K = NCLS
    for key in ([] if partial else order):
        sel = list(key)
        cname = sel_of[key]
        pm = mod + cname
        pieces.append(pm); pcells[pm] = cells_of[key]; pidx[pm] = sel
        present = {recs[n]["_g"] for n in sel}
        cen, wid = [], []
        for g, gk in enumerate(gkeys):
            if g in present:
                cen.append(list(gk[1])); wid.append(list(gk[2]))
            else:
                c, w = lbox[PARAM[fam_name[gk[0]]]]
                cen.append(c); wid.append(w)
        pns = "%s.%s" % (ns, cname)
        f = ["import HRA1C.%sLeaf" % mod, "", HDR,
             "/-! # %s: the far-corner record piece of leaf %s on cell(s) %s (hpAL1RA1 emit_cor_v1) -/" % (pns, mod, cells_of[key]),
             "", "namespace %s" % pns, "", OPENS + "open %s" % ns, "", "noncomputable section", "",
             listblocks("idxL", [str(i) for i in sel], "Nat"),
             "def idx : Nat → Nat := fun n => idxL.getD n 0",
             "def tagN : Nat → Fin %d := fun n => grpOf (idx n)" % G,
             "def kcN : Nat → Nat := fun n => kcL (idx n)",
             "def dat : Nat → RecD := fun n => leafD (idx n)",
             "def cenK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(cen)),
             "def widK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(wid)), "",
             "theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by" % (K, R), "  decide +kernel", "",
             "theorem ckS : allB %d (fun n => shapeOK (mkTK (famG (tagN n)) (dat n)).toKDataA 2 (cenK (tagN n)) (widK (tagN n))) = true := by" % K,
             "  decide +kernel", "",
             "theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem ckRmu : allB %d (fun n => rmuBoxOK (cenK (tagN n)) (widK (tagN n)) (rloG (tagN n)) (rhiG (tagN n)) (mloG (tagN n)) (mhiG (tagN n))) = true := by" % K,
             "  decide +kernel", "",
             "theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := by" % (K, R),
             "  have e := allB_spec %d _ ckIdx n hn" % K, "  simpa using e", "",
             "theorem ckPr_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=" % (K, K),
             "  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)" % (K, K), "",
             "/-- **the far-corner piece** -/",
             "def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=",
             "  pieceCorUD famG cenK widK rloG rhiG mloG mhiG %d tagN kcN dat udat cenU widU" % K,
             "    (fun n hn => leafT (idx n) (idx_lt n hn))",
             "    (fun n hn => allB_spec %d _ ckS n hn) ckU ckUs" % K,
             "    (fun n hn => leafIn (idx n) (idx_lt n hn))",
             "    (fun n hn => leafNz (idx n) (idx_lt n hn))",
             "    (fun n hn => leafP (idx n) (idx_lt n hn))",
             "    (fun n hn => allB_spec %d _ ckRmu n hn)" % K,
             "    ckPr_all (by norm_num)", "",
             "example : RGK1.D3G.PieceC (LeadCoreS 1) := piece", "",
             "end", "", "end %s" % pns, "",
             "#print axioms %s.piece" % pns, ""]
        files["%s.lean" % pm] = "\n".join(f)
    return files
