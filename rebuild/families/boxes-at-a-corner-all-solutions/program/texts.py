"""texts.py: the Lean files of one box, as lists of lines.  The heads name the programs that wrote our files and, in one short word each, their makers; Lean keeps such a head in the compiled file, so they stay as they are."""
from fractions import Fraction
import end_kit as EK
mp = EK.mp; P = EK.P; K = EK.K; Q = EK.Q3; SLACK = 1 << 40; NUM = "(P %d, K %d)" % (P, K)
KILL = {'e3d': '.e3d', 'holder': '.holder', 'imNz': '.imNz', 'reNeg': '.reNeg'}


def fpt(a): return "⟨%d,%d,%d,%d⟩" % tuple(a)
def ftk(f, extra=0): return "⟨[" + ",".join("[" + ",".join(fpt(a) for a in row) + "]" for row in f[0]) + "],[" + ",".join(fpt(a) for a in f[1]) + "],%d⟩" % (f[2] + extra)
def many(fs, extra=0, ind=",\n    "): return "[" + ind.join(ftk(f, extra) for f in fs) + "]"
def n20(*xs): return tuple(mp.nstr(x, 20) for x in xs)


def fr(x):
    q = Fraction(int(mp.mpf(x) * 2 ** 40), 2 ** 40); assert mp.mpf(q.numerator) / q.denominator == mp.mpf(x)
    return '%d' % q.numerator if q.denominator == 1 else '%d / %d' % (q.numerator, q.denominator)


def shape(c0, h0, c1, h1):
    """the box as Lean writes it: centre, half width in units of 2^-P, and k with h1 = 2^-k h0"""
    k = int(mp.nint(-mp.log(h1 / h0, 2))); assert mp.mpf(2) ** (-k) == h1 / h0 and 0 <= k <= P
    for x in (c0, h0, c1): assert mp.mpf(EK.fx(x)) / EK.TWO_P == x
    return "⟨%s, %s, %d, %d⟩" % (fpt(EK.ptc(c0)), fpt(EK.ptc(c1)), EK.fx(h0), k)


def cert(i, r, kind, gap):
    return "noncomputable def c%03d : ClassCertP := ⟨⟨.%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,%s%s, %s⟩,\n  %s,\n  %s⟩" % (i, kind, ftk(r['zf']), r['rad'], ftk(r['A']), many(r['xf']), many(r['rf']), gap, KILL[r['killP']], KILL[r['killM']], ftk(r['sT'], SLACK), many(r['comps'], SLACK))


def band(d, name, PKG, per=10):
    """120 solutions: Data, Base, P00 .. P11 (ten solutions each), Pairs, Final"""
    pre = "Box" + name; ns = "TTREnd1.Box_" + name; recs = d['recs']; assert len(recs) == 120; tc, h, gc, hg = d['box']; out = {}
    head = lambda what: ["/-! %s.%s (ttrEnd1 emit_box_v3.py, 2026-12-22): %s; end-chart box t = %s +- %s, g = %s +- %s %s -/" % ((PKG, pre + what, what) + n20(tc, h, gc, hg) + (NUM,)), ""]
    chunks = [list(range(j, min(120, j + per))) for j in range(0, 120, per)]; n = range(len(chunks)); chk = "checkClassP %d %d (boxDev bp) (baseTOf %d %d %d bp bc)" % (P, K, P, K, Q); op = ["namespace %s" % ns, "", "open TTR41CX.T1", ""]; end = ["", "end %s" % ns]
    def write(what, L): out["%s.%s%s" % (PKG, pre, what)] = L
    def kernel(what): return ["import %s.%sDataV1" % (PKG, pre), "", "set_option maxHeartbeats 0", ""] + head(what) + op
    L = ["import TTREnd1.EndBox2V1", ""] + head("DataV1") + op + ["noncomputable def bp : BoxP := " + shape(tc, h, gc, hg), "", "noncomputable def bc : List TK := [\n" + ",\n".join("  " + ftk(c) for c in d['basecands']) + "]", ""]
    for i, r in enumerate(recs): L += [cert(i, r, r['kind'], "\n  "), ""]
    L += ["noncomputable def cl%02d : List ClassCertP := [%s]" % (j, ", ".join("c%03d" % i for i in ch)) for j, ch in enumerate(chunks)]
    write("DataV1", L + ["", "noncomputable def classes : List ClassCertP := " + " ++ ".join("cl%02d" % j for j in n)] + end)
    write("BaseV1", kernel("BaseV1") + ["theorem base_ok : baseCheck %d %d %d bp bc = true := by decide +kernel" % (P, K, Q), "", "theorem len_ok : classes.length = 120 := by decide +kernel"] + end)
    for j, ch in enumerate(chunks):
        L = kernel("P%02dV1" % j)
        for i in ch: L += ["theorem c%03d_ok : %s c%03d = true := by decide +kernel" % (i, chk, i), ""]
        write("P%02dV1" % j, L + ["theorem cl%02d_ok : cl%02d.all (%s) = true := by" % (j, j, chk), "  simp only [cl%02d, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]" % (j, ", ".join("c%03d_ok" % i for i in ch))] + end)
    write("PairsV1", kernel("PairsV1") + ["theorem pairs_ok : pairsAll (sepPairD %d (boxDev bp)) classes = true := by decide +kernel" % P] + end)
    write("FinalV1", ["import %s.%sBaseV1" % (PKG, pre)] + ["import %s.%sP%02dV1" % (PKG, pre, j) for j in n] + ["import %s.%sPairsV1" % (PKG, pre), ""] + head("FinalV1") + ["namespace %s" % ns, "", "open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB", "",
        "theorem all_ok : ∀ c ∈ classes, %s c = true :=" % chk, "  List.all_eq_true.mp (by simp only [classes, List.all_append, %s, Bool.and_self, Bool.true_and])" % ", ".join("cl%02d_ok" % j for j in n), "",
        "/-- no corner point with `(t, g)` in this box satisfies the hypotheses -/", "theorem box_ok {p : TTRPt} {a2 a3 : ℂ} (hm : TTRMass p) (hh : TTRHypNKB p) (hA3im : p.A3.im < 0)", "    (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = -(a3 ^ 2))",
        "    (h21 : ‖a2‖ ≤ 1) (him : 0 < p.A2.im)", "    (htk : (p.m1 : ℂ) * a2 * a3 + (p.m2 : ℂ) * a3 + (p.m3 : ℂ) * a2 = 0)", "    (hu1 : (31 / 32 : ℝ) ≤ a2.re)", "    {t g : ℝ} (ht0 : 0 < t) (ht4 : t ^ 4 = 1 - a2.re) (hg : a2.im = g * t ^ 2)",
        "    (hbt : |t - (Pt.val %d bp.tc).re| ≤ (bp.h : ℝ) / 2 ^ %d)" % (P, P), "    (hbg : |(g - (Pt.val %d bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ %d) : False :=" % (P, P), "  boxParts_sound base_ok len_ok all_ok pairs_ok hm hh hA3im ha2 ha3 hA2 hA3 h21 him htk hu1 ht0 ht4 hg hbt hbg"] + end)
    return out


def band108(d, name, PKG, per=12):
    """the 108 solutions other than L2, L2d: Bp, D00 .. D08, P00 .. P08 (twelve solutions each), Glue, All"""
    ns = PKG + '.' + name; prog = "ttrInf1 emit_n108_v1.py" if PKG == 'TTRN108' else "ttrGlue1 emit_n108_x1.py = ttrInf1 emit_n108_v1.py with the package name TTRG2.N108X"; recs = d['recs']; assert len(recs) == 108; tc, h, gc, hg = d['box']; out = {}; chunks = [list(range(j, min(108, j + per))) for j in range(0, 108, per)]; n = range(len(chunks))
    head = ["/-! %s: the 108 classes other than L2 / L2d on t = %s +- %s, g = %s +- %s %s; certificate: ttrEdge1 -/" % ((prog,) + n20(tc, h, gc, hg) + (NUM,)), ""]
    def write(what, L): out['%s%sV1' % (ns, what)] = L
    op = ["namespace %s" % ns, "", "open TTR41CX.T1 TTREnd1", ""]; end = ["", "end %s" % ns]; chk = "checkClassP %d %d (boxDev bp) (baseTOf %d %d %d bp bc)" % (P, K, P, K, Q)
    write('Bp', ["import TTREnd1.EndBox2V1", ""] + head + op + ["noncomputable def bp : BoxP := " + shape(tc, h, gc, hg), "", "noncomputable def bc : List TK := [\n" + ",\n".join("  " + ftk(c) for c in d['basecands']) + "]"] + end)
    for j, ch in enumerate(chunks):
        L = ["import TTREnd1.EndBox2V1", ""] + head + op
        for i in ch: L += [cert(i, recs[i], recs[i]['kind'], " "), ""]
        write('D%02d' % j, L + ["noncomputable def cl%02d : List ClassCertP := [%s]" % (j, ", ".join("c%03d" % i for i in ch))] + end)
        write('P%02d' % j, ["import %sBpV1" % ns, "import %sD%02dV1" % (ns, j), "", "set_option maxHeartbeats 0", ""] + head + op + sum([["theorem c%03d_ok : %s c%03d = true := by decide +kernel" % (i, chk, i), ""] for i in ch], []) +
              ["theorem cl%02d_ok : cl%02d.all (%s) = true := by" % (j, j, chk), "  simp only [cl%02d, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]" % (j, ", ".join("c%03d_ok" % i for i in ch))] + end)
    write('Glue', ["import %sBpV1" % ns] + ["import %sD%02dV1" % (ns, j) for j in n] + ["", "set_option maxHeartbeats 0", ""] + head + op + ["noncomputable def classes : List ClassCertP := " + " ++ ".join("cl%02d" % j for j in n), "",
        "theorem base_ok : baseCheck %d %d %d bp bc = true := by decide +kernel" % (P, K, Q), "", "theorem len_ok : classes.length = 108 := by decide +kernel", "",
        "theorem small_ok : classes.all (fun c => Nat.blt (Nat.mul 2 (CB.up (TK.toCB %d (boxDev bp) c.sB))) (Nat.mul 3 (Nat.pow 2 %d))) = true := by decide +kernel" % (P, P), "", "theorem pairs_ok : pairsAll (sepPairD %d (boxDev bp)) classes = true := by decide +kernel" % P] + end)
    write('All', ["import %sGlueV1" % ns] + ["import %sP%02dV1" % (ns, j) for j in n] + [""] + head + op + ["/-- all 108 certificates of this box pass ttrEnd1's class check -/", "theorem all_ok : ∀ c ∈ classes, %s c = true :=" % chk,
        "  List.all_eq_true.mp (by simp only [classes, List.all_append, %s, Bool.and_self, Bool.true_and])" % ", ".join("cl%02d_ok" % j for j in n)] + end)
    return out


def far(d, name, PKG, per=6):
    """twelve solutions that go to infinity at the corner: Data, Base, P0, P1, and the theorem"""
    pc, hp, lc, hl = d['box']; recs = d['recs']; assert len(recs) == 12; ns = PKG + '.' + name; out = {}; prog = "ttrInf1 emit_far_box_v2.py" if PKG == 'TTRInfBox' else "ttrGlue1 emit_far_box_x1.py = ttrInf1 emit_far_box_v2.py with the package name TTRG2.FarX"
    head = ["/-! %s: 12 roots at infinity on the box p = %s +- %s, la = %s +- %s %s -/" % ((prog,) + n20(pc, hp, lc, hl) + (NUM,)), ""]
    def write(what, L): out[ns + what] = L
    L = ["import TTRInf1.FarTwelveV1", ""] + head + ["namespace %s" % ns, "", "open TTR41CX.T1 TTREnd1 TTRInf1", "", "noncomputable def bp : BoxP := " + shape(pc, hp, lc, hl), "", "noncomputable def bc : List TK := [\n" + ",\n".join("  " + ftk(c) for c in d['basecands']) + "]", ""]
    for i, x in enumerate(recs): L += ["noncomputable def c%02d : FarCert := ⟨.%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,\n  %s, %s,\n  %s⟩" % (i, x['kind'], ftk(x['zf']), x['rad'], ftk(x['A']), many(x['xf']), many(x['rf']), KILL[x['killP']], KILL[x['killM']], many(x['comps'], SLACK)), ""]
    write('DataV1', L + ["noncomputable def classes : List FarCert := [%s]" % ", ".join('c%02d' % i for i in range(12)), "", "end %s" % ns])
    imp = ["import %sDataV1" % ns, "", "set_option maxHeartbeats 0", ""] + head + ["namespace %s" % ns, "", "open TTR41CX.T1 TTREnd1 TTRInf1", ""]
    write('BaseV1', imp + ["theorem base_ok : farBaseCheck %d %d %d bp bc = true := by decide +kernel" % (P, K, Q), "", "theorem len_ok : classes.length = 12 := by decide +kernel", "", "theorem pairs_ok : pairsAll (farSep %d (boxDev bp)) classes = true := by decide +kernel" % P, "", "end %s" % ns])
    chk = "farCheck %d %d (boxDev bp) (farBaseT %d %d %d bp bc)" % (P, K, P, K, Q); ch = [list(range(j, min(12, j + per))) for j in range(0, 12, per)]
    for j, c in enumerate(ch): write('P%dV1' % j, imp + sum([["theorem c%02d_ok : %s c%02d = true := by decide +kernel" % (i, chk, i), ""] for i in c], []) + ["end %s" % ns])
    write('V1', ["import %sBaseV1" % ns] + ["import %sP%dV1" % (ns, j) for j in range(len(ch))] + [""] + head + ["namespace %s" % ns, "", "open TTR41CX TTR41CX.T1 R147KTTR TTREnd1 TTRInf1", "",
        "theorem all_ok : ∀ c ∈ classes, %s c = true := by" % chk, "  intro c hc", "  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc", "  rcases hc with %s" % " | ".join(['rfl'] * 12), "\n".join("  · exact c%02d_ok" % i for i in range(12)), "",
        "/-- twelve roots at infinity at every corner point with `(p, la)` in this box -/", "theorem box_ok {p : TTRPt} {a2 a3 : ℂ} {t g : ℝ} (hc : CornerPt p a2 a3 t g) {r la : ℝ} (hr : 0 < r)", "    (htr : t ^ 2 = la * r ^ 3) (hgr : g ^ 2 = 2 - (1 - la) * r ^ 3)",
        "    (hbt : |r - (Pt.val %d bp.tc).re| ≤ (bp.h : ℝ) / 2 ^ %d)" % (P, P), "    (hbg : |(la - (Pt.val %d bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ %d) : FarAt p a2 a3 t (3 / 2) :=" % (P, P), "  farBox_twelve base_ok len_ok all_ok pairs_ok hc hr htr hgr hbt hbg", "",
        "theorem rect_ok {p : TTRPt} {a2 a3 : ℂ} {t g : ℝ} (hc : CornerPt p a2 a3 t g) {r la : ℝ} (hr : 0 < r)", "    (htr : t ^ 2 = la * r ^ 3) (hgr : g ^ 2 = 2 - (1 - la) * r ^ 3)",
        "    (h1 : (%s : ℝ) ≤ r) (h2 : r ≤ %s) (h3 : (%s : ℝ) ≤ la) (h4 : la ≤ %s) : FarAt p a2 a3 t (3 / 2) := by" % tuple(fr(x) for x in (pc - hp, pc + hp, lc - hl, lc + hl)), "  refine box_ok hc hr htr hgr ?_ ?_",
        "  · have e1 : (Pt.val %d bp.tc).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, fr(pc)), "    have e2 : ((bp.h : ℕ) : ℝ) / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, fr(hp)), "    rw [e1, e2, abs_le]; constructor <;> linarith",
        "  · have e1 : (Pt.val %d bp.gc).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, fr(lc)), "    have e2 : ((bp.h : ℕ) : ℝ) / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, fr(hp)), "    have e3 : (2 : ℝ) ^ bp.k = %s := by simp only [bp]; norm_num" % fr(hp / hl),
        "    rw [e1, e2, e3, abs_le]; constructor <;> linarith", "", "end %s" % ns])
    return out


def low(d, name, PKG, per=6):
    """a box near the lower edge: B (box and base), D0 .. (certificates), P0 .. (the kernel's tests), and the theorem over the rectangle"""
    ch = d['chart']; recs = d['recs']; want = 72 if ch == 'A' else 18; assert len(recs) == want; c0, h0, c1, h1 = d['box']; I = [EK.fx(x) for x in (c0, h0, c1, h1)]; assert all(mp.mpf(i) / EK.TWO_P == x for i, x in zip(I, d['box']))
    pre = 'a' if ch == 'A' else ch; ty = 'ACls' if ch == 'A' else 'Unit'; ns = PKG + '.' + name; prog = "ttrInf1 emit_low_box_v1.py" if PKG == 'TTRLowBox' else "ttrGlue1 emit_low_box_x1.py = ttrInf1 emit_low_box_v1.py with the package name TTRG2.LowX"; out = {}; fl = lambda l: many(l)
    head = ["/-! %s: chart %s, x0 = %s +- %s, x1 = %s +- %s, %d classes %s -/" % ((prog, ch) + n20(c0, h0, c1, h1) + (want, NUM)), ""]
    op = ["namespace %s" % ns, "", "open TTR41CX.T1 TTREnd1 TTRLow", ""]; end = ["", "end %s" % ns]; imp = "import TTRLow.%s" % ('BoxAV1' if ch == 'A' else 'BoxMV1'); deep = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
    def write(what, L): out[ns + what + 'V1'] = L
    write('B', [imp, ""] + deep + head + op + ["noncomputable def bp : LBox := ⟨%s, %s, %d, %d⟩" % (fpt(EK.ptc(c0)), fpt(EK.ptc(c1)), I[1], I[3]), "", "noncomputable def bc : List (List TK) := [" + ",\n  ".join(fl(x) for x in d['cands']) + "]", "",
          "theorem base_ok : lbCheck %d %d %d bp %sBase bc = true := by decide +kernel" % (P, K, Q, pre)] + end)
    ks = [list(range(j, min(want, j + per))) for j in range(0, want, per)]; chk = "lowCheck %d %d (lbDev %d) %sChart (lbT %d %d %d bp %sBase bc)" % (P, K, P, pre, P, K, Q, pre); kn = lambda k: '.' + k if k in ('fo', 'holC') else '(.%s)' % k
    for j, c in enumerate(ks):
        L = [imp, ""] + head + op
        for i in c: r = recs[i]; L += ["noncomputable def c%02d : LCert %s := ⟨%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,\n  %s, %s,\n  [%s],\n  %s⟩" % (i, ty, '.' + r['kind'] if ch == 'A' else '()', ftk(r['zf']), r['rad'], ftk(r['A']), fl(r['xf']), fl(r['rf']), kn(r['killP']), kn(r['killM']), ", ".join(fl(x) for x in r['focands']), fl(r['comps'])), ""]
        write('D%d' % j, L + ["noncomputable def cl%d : List (LCert %s) := [%s]" % (j, ty, ", ".join("c%02d" % i for i in c))] + end)
        write('P%d' % j, ["import %sBV1" % ns, "import %sD%dV1" % (ns, j), ""] + deep + head + op + sum([["theorem c%02d_ok : %s c%02d = true := by decide +kernel" % (i, chk, i), ""] for i in c], []) +
              ["theorem cl%d_ok : cl%d.all (%s) = true := by" % (j, j, chk), "  simp only [cl%d, List.all_cons, List.all_nil, %s, Bool.and_true]" % (j, ", ".join("c%02d_ok" % i for i in c))] + end)
    pr = '(aProp %d)' % P if ch == 'A' else '(mProp %d %s)' % (P, 'false' if ch == 'tt' else 'true'); lo0, hi0, lo1, hi1 = (fr(x) for x in (c0 - h0, c0 + h0, c1 - h1, c1 + h1)); rn = range(len(ks))
    T = ["import %sBV1" % ns] + ["import %s%s%dV1" % (ns, x, j) for j in rn for x in 'DP'] + [""] + deep + head + ["namespace %s" % ns, "", "open TTR41CX TTR41CX.T1 R147KTTR TTREnd1 TTRInf1 TTRLow", "", "noncomputable def classes : List (LCert %s) := %s" % (ty, " ++ ".join("cl%d" % j for j in rn)), "",
         "theorem len_ok : classes.length = %d := by decide +kernel" % want, "", "theorem pairs_ok : pairsAll (lowSep %d (lbDev %d) %sChart) classes = true := by decide +kernel" % (P, P, pre), "", "theorem prop_ok : classes.all %s = true := by decide +kernel" % pr, "",
         "theorem all_ok : classes.all (%s) = true := by" % chk, "  simp only [classes, List.all_append, %s, Bool.and_self, Bool.and_true]" % ", ".join("cl%d_ok" % j for j in rn), ""]
    v0, v1 = {'A': ('t', 'g'), 'tt': ('t', 'tau'), 'st': ('sig', 'tau'), 'tr': ('t', 'rho')}[ch]; dimp = {'A': '', 'tt': '', 'st': '\n    {sig : ℝ} (hsig : t = sig * tau)', 'tr': '\n    {rho : ℝ} (hrho : tau = t * rho)'}[ch]; Qp = {'A': 'QA', 'tt': 'QMm', 'st': 'QMp', 'tr': 'QMp'}[ch]
    tauh = "" if ch == 'A' else " {tau : ℝ} (htau : 0 < tau) (hn1 : tau ^ 3 = n1R t g) (ht1 : tau < 2 / 3)"; targ = "" if ch == 'A' else " htau hn1 ht1" + {'tt': '', 'st': ' hsig', 'tr': ' hrho'}[ch]
    write('', T + ["/-- %d root tuples at every corner point over this rectangle -/" % want, "theorem rect_ok {p : TTRPt} {a2 a3 : ℂ} {t g : ℝ} {b : BaseV} (hc : CornerPt p a2 a3 t g) (hb : BaseAt p a2 a3 t b)" + tauh + dimp,
          "    (h1 : (%s : ℝ) ≤ %s) (h2 : %s ≤ %s) (h3 : (%s : ℝ) ≤ %s) (h4 : %s ≤ %s) : Fam b %s %d := by" % (lo0, v0, v0, hi0, lo1, v1, v1, hi1, Qp, want),
          "  have e1 : (Pt.val %d bp.c0).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, fr(c0)), "  have e2 : ((bp.h0 : ℕ) : ℝ) / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, fr(h0)),
          "  have e3 : (Pt.val %d bp.c1).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, fr(c1)), "  have e4 : ((bp.h1 : ℕ) : ℝ) / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, fr(h1)),
          "  have h := %sBox_fam base_ok all_ok pairs_ok prop_ok hc hb%s (by rw [e1, e2, abs_le]; constructor <;> linarith) (by rw [e3, e4, abs_le]; constructor <;> linarith)" % (pre, targ), "  rw [len_ok] at h; exact h"] + end)
    return out
