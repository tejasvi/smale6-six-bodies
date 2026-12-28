"""far_v3.py: the files of one leaf, for as far_v2b, on the second edition of the kinds (kindsFar8b).
X: a leaf as leaves.py reads it from the tables. -> {name of the file: text}"""
import math
from fractions import Fraction as Fr

FAM = {"FA": 0, "FB": 1, "FC": 2, "FD": 3, "FE": 4, "F6": 5, "F7": 6, "FCr": 7}
PARAM = {"FA": "sigma", "FB": "sigma", "FC": "sigma", "FD": "sigma", "FE": "sigma", "F6": "rho", "F7": "rho", "FCr": "sigma"}


HDR = "set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option maxRecDepth 200000\nset_option Elab.async false\n"
OPENS = ("open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HAL1.FAR "
         "HRA1.RA HRA1.LP1C HRA2.Far HRA1.PPN1 HRA1.PPF\n")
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
    return t * t if param == "sigma" else t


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
    lbox = {"sigma": leaf_box("sigma", t0, t1, m0, m1), "rho": leaf_box("rho", t0, t1, m0, m1)}
    # per-group rho bounds (exact): sigma groups lo^2 <= box lo, box hi <= hi^2 (lo = 0 if box lo <= 0); rho groups = box ends
    def rho_bounds(sq, pc, h):
        bl, bh = int(pc) - int(h), int(pc) + int(h)
        KB = 64
        if sq:
            lo = Fr(0) if bl <= 0 else Fr(math.isqrt(bl << (2 * KB - 80)), 2 ** KB)
            hn = math.isqrt(bh << (2 * KB - 80))
            if hn * hn < (bh << (2 * KB - 80)):
                hn += 1
            hi = Fr(hn, 2 ** KB)
        else:
            lo = max(Fr(0), Fr(bl, SC)); hi = Fr(bh, SC)
        return lo, hi
    rhoG = [rho_bounds(PARAM[{v: kk for kk, v in FAM.items()}[k[0]]] == "sigma", k[1][0], k[2][0]) for k in gkeys]
    fam_name = {v: k for k, v in FAM.items()}
    ns = "HRA1C.%s" % mod
    files = {}
    FG = "(Fin %d)" % G
    d = ["import HRA1.FarUV4", "import HRA1.PairLeafV1", "", HDR,
         "/-! # %s (hpAL1RA1 emit_far_v2): %d F+ far records of %s in %d (family, box) groups, and the far u-disc -/"
         % (ns, R, src, G),
         "", "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    d.append(listblocks("famL", [str(k[0]) for k in gkeys], "(Fin 8)"))
    d.append("def famG : Fin %d → Fin 8 := fun a => famL.getD a.val 0" % G)
    d.append(listblocks("grpL", [str(r["_g"]) for r in recs], FG))
    d.append("def grpOf : Nat → Fin %d := fun r => grpL.getD r 0" % G)
    kcs = X.kc
    d.append(listblocks("kcLL", [str(k) for k in kcs], "Nat"))
    d.append("def kcL : Nat → Nat := fun r => kcLL.getD r 0")
    for nm, key in (("ta", "_ta"), ("tb", "_tbi"), ("ma", "_ma"), ("mb", "_mbi")):
        d.append(listblocks(nm + "LL", [str(r[key]) for r in recs], "Nat"))
        d.append("def %sOf : Nat → Nat := fun r => %sLL.getD r 0" % (nm, nm))
    d.append(listblocks("rloL", ["(%d / %d : ℚ)" % (lo.numerator, lo.denominator) for lo, _ in rhoG], "ℚ"))
    d.append("def rloG : Fin %d → ℚ := fun a => rloL.getD a.val 0" % G)
    d.append(listblocks("rhiL", ["(%d / %d : ℚ)" % (hi.numerator, hi.denominator) for _, hi in rhoG], "ℚ"))
    d.append("def rhiG : Fin %d → ℚ := fun a => rhiL.getD a.val 0" % G)
    d.append("def cenU : Nat → Int := fun t => %s.getD t 0" % L1(U["pc"]))
    d.append("def widU : Nat → Int := fun t => %s.getD t 0" % L1(U["h"]))
    d.append("")
    for i, r in enumerate(recs):
        d.append("def d%d : RecD := %s" % (i, recd(r, 7)))
    d.append("def udat : RecD := %s" % recd(U, 2))
    d.append(listblocks("leafL", ["d%d" % i for i in range(R)], "RecD"))
    d.append("def leafD : Nat → RecD := fun r => leafL.getD r d0")
    d.append("/-- records whose cell-index ranges overlap in rho and in m2 (only those can meet in a piece) -/")
    d.append("def compat (r r' : Nat) : Bool := decide (max (taOf r) (taOf r') < min (tbOf r) (tbOf r')) &&")
    d.append("  decide (max (maOf r) (maOf r') < min (mbOf r) (mbOf r'))")
    d.append("/-- the pair check of records r, r': N1-style (same group / farComm) or cross-family rho-scaled -/")
    d.append("def pairL (r r' : Nat) : Bool :=")
    d.append("  pairOK (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (mkTF8b (famG (grpOf r')) (leafD r')).toKDataA")
    d.append("      (decide (grpOf r = grpOf r')) (farComm8 (famG (grpOf r)) (famG (grpOf r'))) 7 sgF ||")
    d.append("    crossOK8 (mkTF8b (famG (grpOf r)) (leafD r)).toKDataA (mkTF8b (famG (grpOf r')) (leafD r')).toKDataA")
    d.append("      (famG (grpOf r)).val (famG (grpOf r')).val (max (rloG (grpOf r)) (rloG (grpOf r'))) (min (rhiG (grpOf r)) (rhiG (grpOf r')))")
    d += ["", "end", "", "end %s" % ns, ""]
    files["%sData.lean" % mod] = "\n".join(d)
    nf = (R + pf - 1) // pf
    REC = "(mkTF8b (famG (grpOf %d)) (leafD %d))"
    for fi in range(nf):
        rs = range(fi * pf, min(R, (fi + 1) * pf))
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckT%d : %s.kcheckT = true := by" % (r, REC % (r, r)), "  decide +kernel", ""]
        f += ["end %s" % ns, ""]
        files["%sCkT%d.lean" % (mod, fi)] = "\n".join(f)
        f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS]
        for r in rs:
            f += ["theorem ckP%d : %s.posT ((kindsFar8b (famG (grpOf %d))).kill (kcL %d)) = true := by" % (r, REC % (r, r), r, r),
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
    RV = "(mkTF8b (famG (grpOf r)) (leafD r))"
    f = ["import HRA1C.%sData" % mod, "", HDR, "namespace %s" % ns, "", OPENS,
         "theorem ckU : (mkUF udat).kcheckT = true := by", "  decide +kernel", "",
         "theorem ckUs : shapeOK (mkUF udat).toKDataA 2 cenU widU = true := by", "  decide +kernel", "",
         "theorem ckIn : allB %d (fun r => boxInR %s.toKDataA (mkUF udat).toKDataA 0 &&" % (R, RV),
         "    boxInR %s.toKDataA (mkUF udat).toKDataA 1) = true := by" % RV, "  decide +kernel", "",
         "theorem ckNz : allB %d (fun r => nzE %s.toKDataA (kindsFar8b (famG (grpOf r))).ex &&" % (R, RV),
         "    nzE %s.toKDataA (kindsFar8b (famG (grpOf r))).ey) = true := by" % RV, "  decide +kernel", "",
         "end %s" % ns, ""]
    files["%sCkB.lean" % mod] = "\n".join(f)
    imps = ["import HRA1C.%sCkT%d" % (mod, fi) for fi in range(nf)] + ["import HRA1C.%sCkP%d" % (mod, fi) for fi in range(nf)]
    imps += ["import HRA1C.%sLPr%d" % (mod, fi) for fi in range(nfL)]
    imps += ["import HRA1C.%sCkB" % mod]
    f = imps + ["", HDR, "namespace %s" % ns, "", OPENS, "noncomputable section", ""]
    f += ["theorem leafT : ∀ r < %d, %s.kcheckT = true := fun r hr =>" % (R, RV), "  match r, hr with"]
    f += ["  | %d, _ => ckT%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafP : ∀ r < %d, %s.posT ((kindsFar8b (famG (grpOf r))).kill (kcL r)) = true :=" % (R, RV),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true :=" % (R, R),
          "  fun r hr =>", "  match r, hr with"]
    f += ["  | %d, _ => ckLP%d" % (r, r) for r in range(R)]
    f += ["  | _ + %d, h => absurd h (by omega)" % R, ""]
    f += ["theorem leafIn : ∀ r < %d, boxInR %s.toKDataA (mkUF udat).toKDataA 0 = true ∧" % (R, RV),
          "    boxInR %s.toKDataA (mkUF udat).toKDataA 1 = true := fun r hr => by" % RV,
          "  have e := allB_spec %d _ ckIn r hr" % R, "  simpa only [Bool.and_eq_true] using e", "",
          "theorem leafNz : ∀ r < %d, nzE %s.toKDataA (kindsFar8b (famG (grpOf r))).ex = true ∧" % (R, RV),
          "    nzE %s.toKDataA (kindsFar8b (famG (grpOf r))).ey = true := fun r hr => by" % RV,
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
             "/-! # %s: the F+ far record piece of leaf %s on cell(s) %s (hpAL1RA1 emit_far_v2) -/" % (pns, mod, cells_of[key]),
             "", "namespace %s" % pns, "", OPENS + "open %s" % ns, "", "noncomputable section", "",
             listblocks("idxL", [str(i) for i in sel], "Nat"),
             "def idx : Nat → Nat := fun n => idxL.getD n 0",
             "def tagN : Nat → Fin %d := fun n => grpOf (idx n)" % G,
             "def kcN : Nat → Nat := fun n => kcL (idx n)",
             "def dat : Nat → RecD := fun n => leafD (idx n)",
             "def cenK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(cen)),
             "def widK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0" % (G, L2(wid)), "",
             "theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by" % (K, R), "  decide +kernel", "",
             "theorem ckS : allB %d (fun n => shapeOK (mkTF8b (famG (tagN n)) (dat n)).toKDataA 2 (cenK (tagN n)) (widK (tagN n))) = true := by" % K,
             "  decide +kernel", "",
             "theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by" % (K, K),
             "  decide +kernel", "",
             "theorem ckRho : allB %d (fun n => rhoBoxOK (sqF (famG (tagN n))) (cenK (tagN n)) (widK (tagN n)) (rloG (tagN n)) (rhiG (tagN n))) = true := by" % K,
             "  decide +kernel", "",
             "theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := by" % (K, R),
             "  have e := allB_spec %d _ ckIdx n hn" % K, "  simpa using e", "",
             "theorem ckPr_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=" % (K, K),
             "  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)" % (K, K), "",
             "/-- **the far piece** -/",
             "def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=",
             "  pieceFarUD8c famG cenK widK rloG rhiG %d tagN kcN dat udat cenU widU" % K,
             "    (fun n hn => leafT (idx n) (idx_lt n hn))",
             "    (fun n hn => allB_spec %d _ ckS n hn) ckU ckUs" % K,
             "    (fun n hn => leafIn (idx n) (idx_lt n hn))",
             "    (fun n hn => leafNz (idx n) (idx_lt n hn))",
             "    (fun n hn => leafP (idx n) (idx_lt n hn))",
             "    (fun n hn => allB_spec %d _ ckRho n hn)" % K,
             "    ckPr_all (by norm_num)", "",
             "example : RGK1.D3G.PieceC (LeadCoreS 1) := piece", "",
             "end", "", "end %s" % pns, "",
             "#print axioms %s.piece" % pns, ""]
        files["%s.lean" % pm] = "\n".join(f)
    return files
