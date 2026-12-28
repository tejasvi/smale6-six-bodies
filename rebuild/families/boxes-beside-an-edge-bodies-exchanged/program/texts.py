"""texts.py: the Lean texts of a box out of its certificates."""
import end_kit as EK
mp = EK.mp; P, K = EK.P, EK.K; SLACK = 1 << 40; PKG = "TTRMirB"
KILL = {'e3d': '.e3d', 'holder': '.holder', 'imNz': '.imNz', 'reNeg': '.reNeg'}


def fpt(a): return "⟨%d,%d,%d,%d⟩" % tuple(a)
def ftk(f, extra=0): return "⟨%s,%s,%d⟩" % ("[" + ",".join("[" + ",".join(fpt(a) for a in row) + "]" for row in f[0]) + "]", "[" + ",".join(fpt(a) for a in f[1]) + "]", f[2] + extra)
def fints(l): return "[" + ",".join("%d" % int(x) for x in l) + "]"


def second(kill, x):
    """what a test needs besides the values: a real polynomial, or the certificate of the matrix"""
    if kill in ("imR", "e3R", "holR"): return "(.%s %s)" % (kill, ftk(x))
    if kill == 'real': return ".real"
    if kill != 'j5': return ".k"
    Q = "[" + ",\n      ".join("[" + ",".join(ftk(y) for y in row) + "]" for row in x['Q']) + "]"; cand = "[" + ",\n      ".join(ftk(y) for y in x['cand']) + "]"
    return "(.j5 ⟨%s, %s,\n      %s,\n      %s,\n      %s⟩)" % (fints(x['ra']), fints(x['cb']), Q, cand, ftk(x['cTau']))


def box(d, name, ratio):
    """{module: lines}; ratio = half width in t / half width in tau, a Fraction"""
    tauc, h, tc, ht = d['box']; recs = d['recs']; assert len(recs) == 120; J = "J" if any(k == 'j5' for r in recs for k, _ in r['kills']) else ""; x = ratio * 2 ** P; r = -((-x.numerator) // x.denominator)
    ns = "Smale6AllMasses.C41Case1EndXYV1.MirTG.BoxMir_%s" % name; pre = "Box%s" % name; out = {}; chunks = [list(range(j, j + 10)) for j in range(0, 120, 10)]; n = range(12); lib = "Smale6AllMasses.C41Case1EndXYV1"
    head = lambda what: ["/-! %s.%s (ttrMirr1 emit_box_mir_v2.py, 2026-12-24): %s; strip y -> 0 of chart XY (bodies 2 and 3 exchanged), box tau = %s +- %s, t = %s +- %s (y = -tau^3, x = 1/t; P %d, K %d) -/" % (
        (PKG, pre + what, what) + tuple(mp.nstr(v, 20) for v in (tauc, h, tc, ht)) + (P, K)), ""]
    chk = "checkClassN%s %d %d (boxDevS bx) (baseTOfS %d %d %d bx bc) true" % (J, P, K, P, K, EK.Q3)
    opens = "open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1EndXTV1 %s %s.WS" % (lib, lib) + (" %s.MirTJ" % lib if J else "")
    def text(what, imports, body, op=opens, ns=ns): out["%s.%s%s" % (PKG, pre, what)] = ["import " + m for m in imports] + [""] + body[0] + head(what) + ["namespace %s" % ns, "", op, ""] + body[1] + ["", "end %s" % ns]
    data = "%s.%sDataV1" % (PKG, pre); long = ["set_option maxHeartbeats 0", ""]
    L = ["noncomputable def bx : BoxS := ⟨%s, %s, %d, %d⟩" % (fpt(EK.ptc(tauc)), fpt(EK.ptc(tc)), EK.fx(h), r), "", "noncomputable def bc : List TK := [\n" + ",\n".join("  " + ftk(c) for c in d['basecands']) + "]", ""]
    for i, c in enumerate(recs):
        (kP, xP), (kM, xM) = c['kills']
        L += ["noncomputable def c%03d : ClassCertS := ⟨⟨.%s, ⟨%s, %d, %s⟩,\n  %s,\n  [],\n  %s, [], [], %s, %s⟩,\n  %s,\n  %s,\n  %s,\n  %s⟩" % (i, c['kind'], ftk(c['zf']), c['rad'], ftk(c['A']), "[" + ",\n    ".join(ftk(x) for x in c['xf']) + "]",
              fints(c['fs']), KILL.get(kP, '.e3d'), KILL.get(kM, '.e3d'), second(kP, xP), second(kM, xM), ftk(c['zsT'], SLACK), "[" + ",\n    ".join(ftk(x, SLACK) for x in c['comps']) + "]"), ""]
    L += ["noncomputable def cl%02d : List ClassCertS := [%s]" % (j, ", ".join("c%03d" % i for i in chunks[j])) for j in n] + ["", "noncomputable def classes : List ClassCertS := " + " ++ ".join("cl%02d" % j for j in n)]
    text("DataV1", ["TTRMirJ.BoxNJV1" if J else "TTRGMir.BoxNV1"], ([], L))
    text("BaseV1", [data], (long, ["theorem base_ok : baseCheckS %d %d %d bx bc = true := by decide +kernel" % (P, K, EK.Q3), "", "theorem len_ok : classes.length = 120 := by decide +kernel"]))
    for j, ch in enumerate(chunks):
        L = []
        for i in ch: L += ["theorem c%03d_ok : %s c%03d = true := by decide +kernel" % (i, chk, i), ""]
        text("P%02dV1" % j, [data], (long, L + ["theorem cl%02d_ok : cl%02d.all (%s) = true := by" % (j, j, chk), "  simp only [cl%02d, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]" % (j, ", ".join("c%03d_ok" % i for i in ch))]))
    text("PairsV1", [data], (long, ["theorem pairs_ok : pairsAll (sepPairDX %d (boxDevS bx)) (classes.map ClassCertS.toJX) = true := by decide +kernel" % P]))
    L = ["theorem all_ok : ∀ c ∈ classes, %s c = true :=" % chk, "  List.all_eq_true.mp (by simp only [classes, List.all_append, %s, Bool.and_self, Bool.true_and])" % ", ".join("cl%02d_ok" % j for j in n), "",
         "/-- every Case-1 point with `y = -tau^3 > 0` and `(tau, 1/x)` in this box has `J7Inj` -/", "theorem box_ok {p : TTRPt} {x y : ℝ} (hc : Case1Pt x y p) (hy : 0 < y) {tau : ℝ} (htau : tau < 0) (htx : tau ^ 3 = -y)",
         "    (hbt : |tau - (Pt.val %d bx.tc).re| ≤ (bx.h : ℝ) / 2 ^ %d)" % (P, P), "    (hbg : |1 / x - (Pt.val %d bx.gc).re| ≤ (bx.h : ℝ) / 2 ^ %d * ((bx.r : ℝ) / 2 ^ %d)) : J7Inj p :=" % (P, P, P),
         "  boxN%s_J7Inj base_ok len_ok all_ok pairs_ok hc hy htau htx hbt hbg" % J]
    op = "open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB R147KTTRW.C1NKB Smale6AllMasses.C41PfaffLift Smale6AllMasses.C41PfaffOps\nopen TTREnd1 Smale6AllMasses.C41PfaffSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer Smale6AllMasses.C41Case1EndXTV1 %s %s.WS" % (lib, lib) + (" %s.MirTJ" % lib if J else "")
    text("FinalV1", ["%s.%sBaseV1" % (PKG, pre)] + ["%s.%sP%02dV1" % (PKG, pre, j) for j in n] + ["%s.%sPairsV1" % (PKG, pre)], ([], L), op)
    return out
