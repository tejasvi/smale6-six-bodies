"""texts.py: the 16 Lean files of one box, as lists of lines.  Forms 3, 4, 5 = three stages of the theorem file that a box uses (C41Case1EndXT.Box3X0V1, Box4X0V1, Box5X0V1), x = boxes at the corner (Box5XDV1).
The heads name the program that wrote our files and, in one short word, its maker; Lean keeps such a head in the compiled file, so they stay as they are."""
import end_kit as EK
mp = EK.mp; P = EK.P; K = EK.K; Q = EK.Q3; SLACK = 1 << 40; PKG = "C1XBox"
KILL = {'e3d': '.e3d', 'holder': '.holder', 'imNz': '.imNz', 'reNeg': '.reNeg', None: '.e3d'}
FORM = {'3': ('Box3X0V1', 'checkClassJX', 'boxPosX_J7Inj', 'boxNegX_J7Inj'), '4': ('Box4X0V1', 'checkClassJ2X', 'boxPosPX_J7Inj', 'boxNegPX_J7Inj'), '5': ('Box5X0V1', 'checkClassJ3X', 'boxPosPX3_J7Inj', 'boxNegPX3_J7Inj'), 'x': ('Box5XDV1', 'checkClassJ3X', 'boxPosPX3_J7Inj', 'boxNegPX3_J7Inj')}


def fpt(a): return "⟨%d,%d,%d,%d⟩" % tuple(a)
def ftk(f, extra=0): return "⟨[" + ",".join("[" + ",".join(fpt(a) for a in row) + "]" for row in f[0]) + "],[" + ",".join(fpt(a) for a in f[1]) + "],%d⟩" % (f[2] + extra)
def fints(l): return "[" + ",".join("%d" % int(x) for x in l) + "]"
def many(fs, extra=0): return "[" + ",\n    ".join(ftk(f, extra) for f in fs) + "]"


def matrix(j):
    """certificate for the 5 x 5 matrix: exponents of rows and columns, an approximate inverse, four inverses, 1 / tau"""
    if j is None: return "none"
    return "(some ⟨%s, %s,\n      [%s],\n      [%s],\n      %s⟩)" % (fints(j['ra']), fints(j['cb']), ",\n      ".join("[" + ",".join(ftk(x) for x in row) + "]" for row in j['Q']), ",\n      ".join(ftk(x) for x in j['cand']), ftk(j['cTau']))


def box(d, name, form, per=10):
    recs = d['recs']; assert len(recs) == 120; tauc, h, tc, ht = d['box']; k = int(mp.nint(-mp.log(ht / h, 2))); assert mp.mpf(2) ** (-k) == ht / h and 0 <= k <= P and abs(tc) > ht and all(mp.mpf(EK.fx(v)) / EK.TWO_P == v for v in (h, tauc, tc))
    imp, check, pos, negt = FORM[form]; tneg = tc < 0; corner = form == 'x'; ns = "Smale6AllMasses.C41Case1End%sV1.Box_%s" % ("XD" if corner else "XT", name); pre = "Box" + name; out = {}
    prog, what_box = ("emit_box_xd_v1.py", "Case-1 double-corner box") if corner else ("emit_box_c1x0_v1.py", "Case-1 x = 0 end-kit box"); more = " Smale6AllMasses.C41Case1EndXTV1" if corner else ""
    head = lambda what: ["/-! %s.%s (ttrEnd1 %s, 2026-12-23): %s; %s tau = %s +- %s, t = %s +- %s (x = -tau^3, t = 1/y; P %d, K %d) -/" % ((PKG, pre + what, prog, what, what_box) + tuple(mp.nstr(x, 20) for x in (tauc, h, tc, ht)) + (P, K)), ""]
    def write(what, L): out["%s.%s%s" % (PKG, pre, what)] = L
    chunks = [list(range(j, min(120, j + per))) for j in range(0, 120, per)]; n = range(len(chunks)); chk = "%s %d %d (boxDev bp) (baseTOfX %d %d %d bp bc) %s" % (check, P, K, P, K, Q, "true" if tneg else "false")
    op = ["namespace %s" % ns, "", "open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps" + more, ""]; end = ["", "end %s" % ns]
    def kernel(what): return ["import %s.%sDataV1" % (PKG, pre), "", "set_option maxHeartbeats 0", ""] + head(what) + op
    L = ["import C41Case1EndXT." + imp, ""] + head("DataV1") + op + ["noncomputable def bp : BoxP := ⟨%s, %s, %d, %d⟩" % (fpt(EK.ptc(tauc)), fpt(EK.ptc(tc)), EK.fx(h), k), "", "noncomputable def bc : List TK := [\n" + ",\n".join("  " + ftk(c) for c in d['basecands']) + "]", ""]
    for i, r in enumerate(recs):
        L += ["noncomputable def c%03d : ClassCertJX := ⟨⟨.%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,\n  %s, %s, %s, %s, %s⟩,\n  %s,\n  %s,\n  %s,\n  %s⟩" % (i, r['kind'], ftk(r['zf']), r['rad'], ftk(r['A']), many(r['xf']), many(r['rf']), fints(r['fs'][0]), fints(r['fs'][1]), fints(r['fs'][2]),
              KILL[r['kills'][0]], KILL[r['kills'][1]], matrix(r['certs'][0]), matrix(r['certs'][1]), ftk(r['zsT'], SLACK), many(r['comps'], SLACK)), ""]
    L += ["noncomputable def cl%02d : List ClassCertJX := [%s]" % (j, ", ".join("c%03d" % i for i in ch)) for j, ch in enumerate(chunks)]
    write("DataV1", L + ["", "noncomputable def classes : List ClassCertJX := " + " ++ ".join("cl%02d" % j for j in n)] + end)
    write("BaseV1", kernel("BaseV1") + ["theorem base_ok : baseCheckX %d %d %d bp bc = true := by decide +kernel" % (P, K, Q), "", "theorem len_ok : classes.length = 120 := by decide +kernel"] + end)
    for j, ch in enumerate(chunks):
        L = kernel("P%02dV1" % j)
        for i in ch: L += ["theorem c%03d_ok : %s c%03d = true := by decide +kernel" % (i, chk, i), ""]
        write("P%02dV1" % j, L + ["theorem cl%02d_ok : cl%02d.all (%s) = true := by" % (j, j, chk), "  simp only [cl%02d, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]" % (j, ", ".join("c%03d_ok" % i for i in ch))] + end)
    write("PairsV1", kernel("PairsV1") + ["theorem pairs_ok : pairsAll (sepPairDX %d (boxDev bp)) classes = true := by decide +kernel" % P] + end)
    hy = "(hy : y < -1)" if tneg else "(hy : 1 ≤ y)"
    write("FinalV1", ["import %s.%sBaseV1" % (PKG, pre)] + ["import %s.%sP%02dV1" % (PKG, pre, j) for j in n] + ["import %s.%sPairsV1" % (PKG, pre), ""] + head("FinalV1") + ["namespace %s" % ns, "",
        "open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB R147KTTRW.C1NKB Smale6AllMasses.C41PfaffLift Smale6AllMasses.C41PfaffOps", "open TTREnd1 Smale6AllMasses.C41PfaffSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer" + more, "",
        "theorem all_ok : ∀ c ∈ classes, %s c = true :=" % chk, "  List.all_eq_true.mp (by simp only [classes, List.all_append, %s, Bool.and_self, Bool.true_and])" % ", ".join("cl%02d_ok" % j for j in n), "",
        "/-- every Case-1 point with `x = -tau^3`, `(tau, 1/y)` in this box (and `%s`) has `J7Inj` -/" % hy[1:-1], "theorem box_ok {p : TTRPt} {x y : ℝ} (hc : Case1Pt x y p) %s {tau : ℝ} (htau : 0 < tau) (htx : tau ^ 3 = -x)" % hy,
        "    (hbt : |tau - (Pt.val %d bp.tc).re| ≤ (bp.h : ℝ) / 2 ^ %d)" % (P, P), "    (hbg : |(1 / y - (Pt.val %d bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ %d) : J7Inj p :=" % (P, P), "  %s base_ok len_ok all_ok pairs_ok hc hy htau htx hbt hbg" % (negt if tneg else pos)] + end)
    return out
