"""leaf_v8.py: the files of one leaf, for as leaf_v7, with the family LF.
X: a leaf as leaves.py reads it from the tables. -> {name of the file: text}"""
from fractions import Fraction as Fr

GROUP = {"L": 0, "B": 1, "X": 2, "MI": 3, "PDL": 4, "LF": 5}
PARAM = {"L": "eps", "X": "eps", "B": "tau", "MI": "eps,m2,kappa", "PDL": "eps,m2", "LF": "eps"}
HDR = "set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option maxRecDepth 200000\nset_option Elab.async false\n"
OPENS = "open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.GK HAL1.LP1 HRA1.RA HRA1.PPN1 HRA1.LP1C HRA2.PPM HRA1.PPM HRA1.PPMX HRA2.KI HRA2.PDL HRA2.PMP HRA2.PDLP HRA1.PPMC\n"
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
    return t ** 3 if param.split(",")[0] == "eps" else t


def kappa(e, m2):
    """kappa = eps^3 / H, H = 1 - eps - 2 m2 + eps^3 (mu = 1)"""
    H = 1 - e - 2 * m2 + e ** 3
    return e ** 3 / H


def kappa_range(t0, t1, m0, m1):
    """exact kappa image of [t0, t1] x [m0, m1] (eps = tau^3): kappa increases in eps (3 (1 - 2 m2) - 2 eps > 0) and in m2 (H > 0)"""
    e0, e1 = t0 ** 3, t1 ** 3
    return kappa(e0, m0), kappa(e1, m1)


def out_box(lo, hi):
    """smallest integer box (scale SC) [c - w, c + w] containing [lo, hi]"""
    a = (lo * SC).numerator // (lo * SC).denominator          # floor
    bq = hi * SC
    b = -((-bq.numerator) // bq.denominator)                   # ceil
    c = (a + b) // 2
    w = max(c - a, b - c)
    return c, w


def leaf_box(param, t0, t1, m0, m1):
    a, b = pmap(param, t0), pmap(param, t1)
    c = [(a + b) / 2 * SC, (m0 + m1) / 2 * SC]
    w = [(b - a) / 2 * SC, (m1 - m0) / 2 * SC]
    return [int(x) for x in c], [int(x) for x in w]


def leaf_box_mi(t0, t1, m0, m1):
    c, w = leaf_box("eps", t0, t1, m0, m1)
    klo, khi = kappa_range(t0, t1, m0, m1)
    kc, kw = out_box(klo, khi)
    return c + [kc], w + [kw]


def files(X):
    mod, src, recs, U, pf = X.mod, X.src, X.recs, X.U, 12
    R, G, gkeys, tbr, mbr = len(recs), len(X.gkeys), X.gkeys, X.tbr, X.mbr
    t0, t1, m0, m1 = tbr[0], tbr[-1], mbr[0], mbr[-1]
    order, sel_of, cells_of = X.cells()
    partial = False
    lbox = {"L": leaf_box("eps", t0, t1, m0, m1), "X": leaf_box("eps", t0, t1, m0, m1), "B": leaf_box("tau", t0, t1, m0, m1)}
    lbox["PDL"] = leaf_box("eps", t0, t1, m0, m1)
    lbox["LF"] = leaf_box("eps", t0, t1, m0, m1)
    if any(r["chart"] == "MI" for r in recs):
        if any(r["chart"] == "PDL" for r in recs):
            c_, w_ = leaf_box("eps", t0, t1, m0, m1)
            lbox["MI"] = (c_ + [SC // 2], w_ + [SC // 2])          # kappa in [0, 1]: h >= 0 on PP-M (the wall cells reach H -> 0)
        else:
            lbox["MI"] = leaf_box_mi(t0, t1, m0, m1)
    fam_name = {0: "L", 1: "B", 2: "X", 3: "MI", 4: "PDL", 5: "LF"}
    ns = "HRA1C.%s" % mod
    files = {}
    FG = "(Fin %d)" % G
    # leaf data
    u4 = True
    KU = "kindsMPC sdL"
    PW = "piecePMXC sdL"
    d = ["import HRA1.PPMCornerFamV1", "import HRA1.PairLeafV1", "", HDR,
         "/-! # %s (hpAL1RA1 emit_leaf_v8): %d records of %s in %d (family, box) groups, and the u-disc -/" % (ns, R, src, G),
         "", "namespace %s" % ns, "", OPENS, "noncomputable section", "",
         "def sdL : Bool := %s" % X.sd,
         "def code : Fin 9 → Fin 10 := fun a => [0, 2, 1, 3, 5, 7, 6, 8, 9].getD a.val 0"]
    d.append(listblocks("famL", [str(k[0]) for k in gkeys], "(Fin 9)"))
    d.append("def famG : Fin %d → Fin 9 := fun a => famL.getD a.val 0" % G)
    d.append("def codeG : Fin %d → Fin 10 := fun a => code (famG a)" % G)
    d.append(listblocks("grpL", [str(r["_g"]) for r in recs], FG))
    d.append("def grpOf : Nat → Fin %d := fun r => grpL.getD r 0" % G)
    kcs = X.kc
    d.append(listblocks("kcLL", [str(k) for k in kcs], "Nat"))
    d.append("def kcL : Nat → Nat := fun r => kcLL.getD r 0")
    for nm, key in (("ta", "_ta"), ("tb", "_tbi"), ("ma", "_ma"), ("mb", "_mbi")):
        d.append(listblocks(nm + "LL", [str(r[key]) for r in recs], "Nat"))
        d.append("def %sOf : Nat → Nat := fun r => %sLL.getD r 0" % (nm, nm))
    d.append("def cenU : Nat → Int := fun t => %s.getD t 0" % L1(U["pc"]))
    d.append("def widU : Nat → Int := fun t => %s.getD t 0" % L1(U["h"]))
    d.append("")
    for i, r in enumerate(recs):
        d.append("def d%d : RecD := %s" % (i, recd(r, r["n"], r["k"])))
    d.append("def udat : RecD := %s" % recd(U, 2))
    d.append(listblocks("leafL", ["d%d" % i for i in range(R)], "RecD"))
    d.append("def leafD : Nat → RecD := fun r => leafL.getD r d0")
    d.append("/-- records whose cell-index ranges overlap in tau and in m2 (only those can meet in a piece) -/")
    d.append("def compat (r r' : Nat) : Bool := decide (max (taOf r) (taOf r') < min (tbOf r) (tbOf r')) &&")
    d.append("  decide (max (maOf r) (maOf r') < min (mbOf r) (mbOf r'))")
    d.append("/-- the pair check of records r, r' (same flag = same (family, box) group) -/")
    d.append("def pairL (r r' : Nat) : Bool := pairMPC (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (mkTMPC sdL (codeG (grpOf r')) (leafD r')).toKDataA (decide (grpOf r = grpOf r')) (commMPC (codeG (grpOf r)) (codeG (grpOf r'))) 8 (codeG (grpOf r)) (codeG (grpOf r')) (HhiU cenU widU)")
    d += ["", "end", "", "end %s" % ns, ""]
    files["%sData.lean" % mod] = "\n".join(d)
    # per-record checks, one declaration each, pf records per file
    nf = (R + pf - 1) // pf
    for fi in range(nf):
        rs = range(fi * pf, min(R, (fi + 1) * pf))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckT%d : (mkTMPC sdL (codeG (grpOf %d)) (leafD %d)).kcheckT = true := by" % (r, r, r), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkT%d.lean" % (mod, fi)] = "\n".join(f)
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckP%d : (mkTMPC sdL (codeG (grpOf %d)) (leafD %d)).posT ((%s (codeG (grpOf %d))).kill (kcL %d)) = true := by"
                  % (r, r, r, KU, r, r), "  decide +kernel", ""]
            f += ["theorem ckD%d : allB (kindsMPC sdL (codeG (grpOf %d))).dposN (fun c => (mkTMPC sdL (codeG (grpOf %d)) (leafD %d)).posT ((kindsMPC sdL (codeG (grpOf %d))).dpos c)) = true := by"
                  % (r, r, r, r, r), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkP%d.lean" % (mod, fi)] = "\n".join(f)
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
         "theorem ckIn : allB %d (fun r => boxInR (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 0 &&" % R,
         "    boxInR (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 1) = true := by", "  decide +kernel", "",
         "theorem ckNz : allB %d (fun r => nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (kindsMPC sdL (codeG (grpOf r))).ex &&" % R,
         "    nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (kindsMPC sdL (codeG (grpOf r))).ey) = true := by", "  decide +kernel", "",
         "theorem ckDnz : allB %d (fun r => allB (kindsMPC sdL (codeG (grpOf r))).dnzN (fun c => nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA ((kindsMPC sdL (codeG (grpOf r))).dnz c))) = true := by" % R,
         "  decide +kernel", "",
         "end %s" % ns, ""]
    files["%sCkB.lean" % mod] = "\n".join(f)
    # leaf facts
    imps = ["import HRA1C.%sCkT%d" % (mod, fi) for fi in range(nf)] + ["import HRA1C.%sCkP%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sLPr%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sCkB" % mod]
    f = imps + ["", HDR, "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    f += ["theorem leafT : ∀ r < %d, (mkTMPC sdL (codeG (grpOf r)) (leafD r)).kcheckT = true := fun r hr =>" % R, "  match r, hr with"]
    f += ["  | %d, _ => ckT%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafP : ∀ r < %d, (mkTMPC sdL (codeG (grpOf r)) (leafD r)).posT ((%s (codeG (grpOf r))).kill (kcL r)) = true :=" % (R, KU),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafDpos : ∀ r < %d, allB (kindsMPC sdL (codeG (grpOf r))).dposN (fun c => (mkTMPC sdL (codeG (grpOf r)) (leafD r)).posT ((kindsMPC sdL (codeG (grpOf r))).dpos c)) = true :=" % R,
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckD%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true :=" % (R, R),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckLP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafIn : ∀ r < %d, boxInR (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 0 = true ∧" % R,
          "    boxInR (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (mkU udat).toKDataA 1 = true := fun r hr => by",
          "  have e := allB_spec %d _ ckIn r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "theorem leafNz : ∀ r < %d, nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (kindsMPC sdL (codeG (grpOf r))).ex = true ∧" % R,
          "    nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA (kindsMPC sdL (codeG (grpOf r))).ey = true := fun r hr => by",
          "  have e := allB_spec %d _ ckNz r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "theorem leafDnz : ∀ r < %d, allB (kindsMPC sdL (codeG (grpOf r))).dnzN (fun c => nzE (mkTMPC sdL (codeG (grpOf r)) (leafD r)).toKDataA ((kindsMPC sdL (codeG (grpOf r))).dnz c)) = true :=" % R,
          "  fun r hr => allB_spec %d _ ckDnz r hr" % R, "",
          "end", "", "end %s" % ns, ""]
    files["%sLeaf.lean" % mod] = "\n".join(f)
    # pieces: one module each
    pieces = []
    pcells = {}
    pidx = {}
    K = NCLS
    for key in order:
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
                c, w = lbox[fam_name[gk[0]]]
                cen.append(c); wid.append(w)
        pns = "%s.%s" % (ns, cname)
        f = ["import HRA1C.%sLeaf" % mod, "", HDR,
             "/-! # %s: the PP-M N1 record piece of leaf %s on cell(s) %s (hpAL1RA1 emit_leaf_v8) -/" % (pns, mod, cells_of[key]),
             "", "namespace %s" % pns, "", OPENS + "open %s" % ns, "", "noncomputable section", "",
             listblocks("idxL", [str(i) for i in sel], "Nat"),
             "def idx : Nat → Nat := fun n => idxL.getD n 0",
             "def tagN : Nat → Fin %d := fun n => grpOf (idx n)" % G,
             "def kcN : Nat → Nat := fun n => kcL (idx n)",
             "def dat : Nat → RecD := fun n => leafD (idx n)",
             "def cenK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(cen)),
             "def widK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(wid)), "",
             "theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by" % (K, R), "  decide +kernel", "",
             "theorem ckS : allB %d (fun n => shapeOK (mkTMPC sdL (codeG (tagN n)) (dat n)).toKDataA (kindsMPC sdL (codeG (tagN n))).k (cenK (tagN n)) (widK (tagN n))) = true := by" % K,
             "  decide +kernel", "",
             "theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := by" % (K, R),
             "  have e := allB_spec %d _ ckIdx n hn" % K, "  simpa using e", "",
             "theorem ckPr_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=" % (K, K),
             "  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)" % (K, K), "",
             "/-- **the piece** -/",
             "def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=",
             "  %s codeG cenK widK %d tagN kcN 8 dat udat cenU widU" % (PW, K),
             "    (fun n hn => leafT (idx n) (idx_lt n hn))",
             "    (fun n hn => allB_spec %d _ ckS n hn) ckU ckUs" % K,
             "    (fun n hn => leafIn (idx n) (idx_lt n hn))",
             "    (fun n hn => leafNz (idx n) (idx_lt n hn))",
             "    (fun n hn => leafP (idx n) (idx_lt n hn))",
             "    (fun n hn => leafDnz (idx n) (idx_lt n hn))",
             "    (fun n hn => leafDpos (idx n) (idx_lt n hn))",
             "    ckPr_all (by norm_num)", "",
             "example : RGK1.D3G.PieceC (LeadCoreS 1) := piece", "",
             "end", "", "end %s" % pns, "",
             "#print axioms %s.piece" % pns, ""]
        files["%s.lean" % pm] = "\n".join(f)
    return files
