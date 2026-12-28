#!/usr/bin/env python3
"""case1.py MODULE OUT      writes the Lean text of MODULE to OUT/MODULE.lean
case1.py --tile PREFIX OUT [PROCESSES]   all files of one tile
case1.py --list            all names

A tile is a rectangle of the two parameters (c1, c2), cut into boxes by halving. data/tiles.tsv has one line a tile: prefix of the module names, kit, order Kd, form of the definitions, chart,
centre and half widths, how the first approximation of a root as a function of the parameters is found, and the tree of the halvings in depth-first order (x, y: halve the first or second parameter; s, q, f: a box; s = 120 single
roots, q = four roots through zero, f = two roots that meet, enclosed together, e = a box that a theorem of another family covers: its name stands in the next field). The last field names boxes whose roots
are reached as in the search, because two roots lie so close to a singular point that the last digits depend on the way: from the centre of the box that was halved, or, with a b behind the number, from the centre of the box before. data/starts/PREFIX.txt.xz has one line for each box: its 120 (small y: 108) roots s in the order of the text, real and imaginary part as
shortest decimals of a double and a number for the branches of the cube root (0, 1, 2) and of the three square roots (4, 8, 16: the other sign). All other numbers of a certificate follow from the box and these roots; they are made with whole numbers of fixed scale 2^128 by the same steps as the checker in Lean."""
import sys, os, json, lzma, fractions
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); DATA = os.path.join(HERE, "..", "data"); F = fractions.Fraction
N = "Smale6AllMasses."; T1 = "open TTR41CX.T1"; PF = " %sC41PfaffOps %sC41Case1Ops" % (N, N); V6O = " %sC41Case1XYV6Ops" % N
# kit: modules of the operations and of the soundness theorem, their name spaces, names of types and checks, openings of the base and of the data file
KIT = {
 "XY": dict(ops="C41Case1Ops_v1", ons=N + "C41Case1Ops", snd="C41Case1_v1", sns=N + "C41Case1", bc="BaseCertC1XY", dc="Degen9Cert", cls="C1ClassCert", st="checkC1XYStruct", ck="checkC1XYClasses", box="boxCovered1_of_c1xy", ob=T1 + PF, od=T1 + PF),
 "XT": dict(ops="C41Case1XTOps_v1", ons=N + "C41Case1XTOps", snd="C41Case1XT_v1", sns=N + "C41Case1XT", bc="BaseCertC1XT", dc="Degen9Cert", cls="C1XTClassCert", st="checkC1XTStruct", ck="checkC1XTClasses", box="boxCovered1_of_c1xt", ob=T1 + PF, od=T1 + PF),
 "XTR": dict(ops="C41C1HRedXTOps_v1", ons=N + "C41Case1XTOps " + N + "C41C1HRedXTOps", snd="C41C1HRedXT_v1", sns=N + "C41Case1XT " + N + "C41C1HRedXT", bc="BaseCertC1XT", dc="Degen9Cert", cls="C1XTClassCertR", st="checkC1XTStructR", ck="checkC1XTClassesR", box="boxCovered1_of_c1xtR", ob=T1 + PF, od=T1 + PF),
 "V6": dict(ops="C41Case1XYOps_v6", ons=N + "C41Case1XYV6Ops", snd="C41Case1XY_v6", sns=N + "C41Case1XYV6", bc="BaseCertC1XY", dc="Degen9XYV6Cert", cls="C1ClassCert", st="checkC1XYStructV6", ck="checkC1XYClassesV6", box="boxCovered1_of_c1xy_v6", ob=T1 + PF, od=T1 + PF),
 "V7": dict(ops="C41Case1XYOps_v7", ons=N + "C41Case1XYV7Ops", snd="C41Case1XY_v7A", sns=N + "C41Case1XYV7", bc="BaseCertC1XY", dc="Degen9XYV6Cert", cls="C1ClassCertV7", ck="checkC1XYClassesV7", ob=T1 + PF + V6O, od=T1 + PF + V6O),
 "Y0": dict(ops="C41Case1Y0Ops_v1", ons=N + "C41Case1Y0Ops", snd="C41Case1Y0_v1", sns=N + "C41Case1Y0", bc="BaseCertC1XY", dc="Degen9XYV6Cert", cls="Y0ClassCert", ck="checkC1Y0Classes", box="boxCovered1_of_c1y0_v1", ob=T1, od=T1 + PF + V6O)}
CHUNK = 24
class Tile:
    def __init__(s, line):
        s.pre, s.kit, kd, s.form, s.chart, c1, c2, r1, r2, s.fit, s.tree, other, walk = line.rstrip("\n").split("\t"); s.kd = int(kd); s.other = other.split(",") if other else []; s.walk = {int(q.rstrip("b")): q[-1] == "b" for q in walk.split(",") if q}; s.K = KIT[s.kit]; s.id = s.pre.split("_", 1)[1]; s.ns = N + s.pre; s.d = "noncomputable def" if s.form == "n" else "def"
        s.leaves = []; s.nodes = []; s.ext = []; s.up = []; s.box = (F(c1), F(c2), F(r1), F(r2)); s.pos = 0; s.root = s._read(*s.box, None); assert s.pos == len(s.tree), s.pre
    def _read(s, c1, c2, r1, r2, up):
        k = s.tree[s.pos]; s.pos += 1
        if k in "sqf": s.leaves.append((k, c1, c2, r1, r2)); s.up.append(up); return "leaf_%d" % (len(s.leaves) - 1)
        if k == "e": s.ext.append((c1, c2, r1, r2)); return "ext_%d" % (len(s.ext) - 1)
        me = (c1, c2)
        if k == "x": h = r1 / 2; a = s._read(c1 - h, c2, h, r2, me); b = s._read(c1 + h, c2, h, r2, me)
        else: h = r2 / 2; a = s._read(c1, c2 - h, r1, h, me); b = s._read(c1, c2 + h, r1, h, me)
        s.nodes.append((k, a, b, c1, c2, r1, r2)); return "cov_%d" % (len(s.nodes) - 1)
    def parts(s, i):   # the checks of box i: name of the theorem, name of the list
        k = s.leaves[i][0]
        if s.kit == "Y0": return ["N%d" % c for c in range(4)] + ["F"]
        return ["P%d" % c for c in range(6 if k == "q" else 5)]
    def names(s):
        yield s.pre + "_Anc"
        for i in range(len(s.leaves)):
            for q in ["D", "S"] + s.parts(i): yield "%s_L%d_%s" % (s.pre, i, q)
        yield s.pre + "_Final"
def tiles(): return [Tile(l) for l in open(os.path.join(DATA, "tiles.tsv")) if l.strip() and l[0] != "#"]
def find(module):
    for l in open(os.path.join(DATA, "tiles.tsv")):
        if l[0] != "#" and module.startswith(l.split("\t", 1)[0] + "_"): return Tile(l)
    sys.exit("no tile for " + module)
real = lambda f: "(%d : Real)" % f.numerator if f.denominator == 1 else "((%d : Real) / (%d : Real))" % (f.numerator, f.denominator)
def base(t):
    import quantities as G
    return ["import " + t.K["ops"], "namespace " + t.ns, t.K["ob"], "abbrev c1P : Nat := %d" % G.P, "abbrev c1K : Nat := %d" % G.K, "abbrev c1Kd : Nat := %d" % t.kd, "abbrev c1S3h : Nat := %d" % G.SQRT3_HALF,
            t.d + " p00 (rp ip : Nat) : Pt := Pt.mk rp 0 ip 0", t.d + " p01 (rp iq : Nat) : Pt := Pt.mk rp 0 0 iq", t.d + " p10 (rq ip : Nat) : Pt := Pt.mk 0 rq ip 0", t.d + " p11 (rq iq : Nat) : Pt := Pt.mk 0 rq 0 iq",
            t.d + " tk0 (co : List (List Pt)) : TK := TK.mk co [] 0", "end " + t.ns, ""]
def check(t, i, q):
    k = t.leaves[i][0]; K = t.K; a = "c1P c1K c1Kd c1S3h x0 y0 dx dy bc"
    if q == "S":
        st = "checkC1Y0Struct %s dc nearAll farAll" % a if t.kit == "Y0" else {"s": "checkC1XYStructV7 %s dc clsAll", "q": "checkC1XYQuadStructV7 %s dc quadList otherList", "f": "checkC1XYFold2StructV7 %s dc clsAll fc"}[k] % a if t.kit == "V7" else "%s %s dc clsAll" % (K["st"], a)
        th = "okStruct : %s = true" % st
    elif t.kit == "Y0": th = "okF : checkC1Y0Classes c1P c1K c1Kd x0 y0 dx dy bc false farAll = true" if q == "F" else "okN%s : checkC1Y0Classes c1P c1K c1Kd x0 y0 dx dy bc true near%s = true" % (q[1:], q[1:])
    elif t.kit == "V7": th = "okP%s : checkC1XYClassesV7 c1P c1K c1Kd x0 y0 dx dy bc cls%s = true" % (q[1:], q[1:])
    else: th = "okP%s : %s %s cls%s = true" % (q[1:], K["ck"], a, q[1:])
    return ["import %s_L%d_D" % (t.pre, i), "namespace %s.L%d" % (t.ns, i), "open %s %s" % (K["ons"], t.ns), "theorem %s := by decide +kernel" % th, "end %s.L%d" % (t.ns, i), ""]
GLUE = open(os.path.join(HERE, "glue.lean")).read().split("\n")[:-1]
def final(t):
    K = t.K; snd = "C41Case1XY_v7" if t.kit == "V7" and "q" in t.tree else K["snd"]; o = ["import Mathlib", "import " + snd, "import %s_Anc" % t.pre]
    for i in range(len(t.leaves)): o += ["import %s_L%d_%s" % (t.pre, i, q) for q in ["S"] + t.parts(i)]
    o += ["import TWC_%s_Final" % x for x in t.other]
    o += ["namespace %s.Final" % t.ns, "open TTR41CX.T1 R147KTTRW.C1NKB %s %s %s" % (K["ons"], K["sns"], t.ns), ""] + GLUE; ch = "C1Chart." + t.chart; eq = " ".join(["(by norm_num)"] * 4)
    for i, (k, c1, c2, r1, r2) in enumerate(t.leaves):
        l = "%s.L%d" % (t.ns, i); rf = "(rfl : %s.x0.ip = %s.x0.iq) (rfl : %s.y0.ip = %s.y0.iq) %s.okStruct" % (l, l, l, l, l); xy = "%s.x0 %s.y0 %s.dx %s.dy %s.bc" % (l, l, l, l, l); s3 = "" if t.kit in ("V7", "Y0") else " c1S3h"
        def app(first, last, extra=""):
            c = "%s.ok%s" % (l, first)
            for j in last: c = "(%s_append c1P c1K c1Kd%s %s%s _ _ %s %s.ok%s)" % (K["ck"], s3, xy, extra, c, l, j)
            return c
        o.append("private lemma leaf_%d : BoxCovered1 %s %s %s %s %s := by" % (i, ch, real(c1), real(c2), real(r1), real(r2)))
        if t.kit == "Y0": h = "boxCovered1_of_c1y0_v1 %s %s %s.okF" % (rf, app("N0", ["N1", "N2", "N3"], " true"), l)
        elif t.kit == "V7" and k == "q": h = "boxCovered1_of_c1xy_quad_v7 %s (checkC1XYClassesV7_append c1P c1K c1Kd %s %s.quadList %s.otherList %s.okP0 %s)" % (rf, xy, l, l, l, app("P1", ["P2", "P3", "P4", "P5"]))
        else: h = "%s %s %s" % ({"s": "boxCovered1_of_c1xy_v7", "f": "boxCovered1_of_c1xy_fold2_v7"}[k] if t.kit == "V7" else K["box"], rf, app("P0", ["P1", "P2", "P3", "P4"]))
        o.append("  have h := " + h); p = "p00, p01, p10, p11, Pt.val, dv, c1P]"
        o.append("  exact box_of_eq h (by norm_num [%s.x0, %s) (by norm_num [%s.y0, %s) (by norm_num [%s.dx, c1P]) (by norm_num [%s.dy, c1P])" % (l, p, l, p, l, l))
    for j, (b, x) in enumerate(zip(t.ext, t.other)): o += ["private lemma ext_%d : BoxCovered1 %s %s :=" % (j, ch, " ".join(real(z) for z in b)), "  box_of_eq TTRFar1.CWC.%s.Final.tile_%s_covered %s" % (x, x, eq)]
    o.append("")
    for j, (k, a, b, c1, c2, r1, r2) in enumerate(t.nodes): o += ["private lemma cov_%d : BoxCovered1 %s %s %s %s %s :=" % (j, ch, real(c1), real(c2), real(r1), real(r2)), "  split_%s (box_of_eq %s %s) (box_of_eq %s %s)" % (k, a, eq, b, eq)]
    o += ["", "theorem tile_%s_covered : BoxCovered1 %s %s :=" % (t.id, ch, " ".join(real(x) for x in t.box)), "  " + t.root, "", "end %s.Final" % t.ns, ""]
    if t.kit in ("XY", "XT", "XTR"): o += ["#print axioms %s.Final.tile_%s_covered" % (t.ns, t.id), ""]
    return o
# ---- the data file of one box
REC = {"Y0": 108}; STARTS = {}
def record(t, i):
    n = REC.get(t.kit, 120)
    if t.pre not in STARTS:
        STARTS.clear()
        with lzma.open(os.path.join(DATA, "starts", t.pre + ".txt.xz"), "rt") as f: STARTS[t.pre] = f.read().split("\n")
    w = STARTS[t.pre][i].split(); assert len(w) == 3 * n; return [(float(w[j]), float(w[j + 1]), int(w[j + 2])) for j in range(0, 3 * n, 3)]
def polished(t, i, dps=60):
    """the roots (s, v, u12, u13, u23) of box i in the order of the text: v = w^k (cube root), u = +- 1 / square root, then Newton steps to 50 digits"""
    import mpmath as mp, kit_first as C1
    k, c1, c2, _, _ = t.leaves[i]; ch = t.chart; rec = record(t, i)
    with mp.workdps(80):
        x = mp.mpf(c1.numerator) / c1.denominator; y = mp.mpf(c2.numerator) / c2.denominator; bn = C1.base_num_c1(ch, x, y); w = mp.exp(2j * mp.pi / 3); A2 = bn["A2"]; out = []; sc = y if t.kit == "Y0" else mp.mpf(1)
        def tup(s, b):
            v = mp.cbrt(bn["mu3h"] - bn["mu2"] * A2 * s**3) * w ** (b & 3); T12 = -(1 - A2) * (A2 * s**2 - v**2)
            if ch == "XY": T13 = -(1 - bn["A3"]) * (bn["A3"] - v**2); T23 = (A2 - bn["A3"]) * (bn["A3"] - A2 * s**2)
            else: q = bn["t"]**2; T13 = (1 + q) * (1 + q * v**2); T23 = -(1 + A2 * q) * (1 + A2 * q * s**2)
            return (s, v) + tuple((-1 if b >> j & 1 else 1) / mp.sqrt(T) for j, T in ((2, T12), (3, T13), (4, T23)))
        for a, b, m in rec:
            z = C1.polish_root_c1(ch, bn, tup(sc * mp.mpc(a, b if abs(b) > 1e-40 else 0), m), steps=12)
            if 0 < abs(b) < 1e-40: z = (mp.mpc(z[0].real, b),) + tuple(z[1:])   # a real root: the sign of this tiny part decides from which cube root the floating point fit starts
            out.append(z)
        if t.kit == "Y0": out = [(s / y, v / y, y * a, y * b, y * c) for s, v, a, b, c in out]
    if i in t.walk:
        import kit_six as XY6, kit_small_y as Y0
        u, w = [mp.mpf(q.numerator) / q.denominator for q in (t.leaves[i - 1][1:3] if t.walk[i] else t.up[i])]; f = WAY[t.kit]; g = (lambda *a: f(ch, *a)) if t.chart == "XT" or t.kit == "XY" else f
        with mp.workdps(60): out = g(u, w, x, y, back(ch, x, y, u, w, out, t.kit == "Y0"))
    for j, z in exact(t, i).items(): out[j] = tuple(mp.mpc(*q) for q in z)
    return out
EXACT = {}
def exact(t, i):   # data/exact.json: a few roots with 70 digits, as the search left them (see README.md)
    f = os.path.join(DATA, "exact.json")
    if DATA not in EXACT: EXACT[DATA] = json.load(open(f)) if os.path.exists(f) else {}
    return {int(j): z for j, z in EXACT[DATA].get("%s %d" % (t.pre, i), {}).items()}
def back(ch, x, y, u, w, rts, small, n=48):
    """the same roots at the centre (u, w) of the box that was halved: each one followed for itself from (x, y) in n small steps"""
    import mpmath as mp, kit_first as C1
    bn = [C1.base_num_c1(ch, x + (u - x) * k / n, y + (w - y) * k / n) for k in range(1, n + 1)]; out = []
    for s, v, a, b, c in rts:
        r = (y * s, y * v, a / y, b / y, c / y) if small else (s, v, a, b, c)
        for q in bn: r = C1.polish_root_c1(ch, q, r, steps=12)
        out.append((r[0] / w, r[1] / w, w * r[2], w * r[3], w * r[4]) if small else r)
    return out
WAY = {}
def certificate(t, i):
    import quantities as G, kit_first as C1, kit_six as XY6, kit_seven as V7
    if not WAY:
        import kit_small_y
        WAY.update(XT=C1.continue_120_roots_c1, XY=C1.continue_120_roots_c1, XTR=C1.continue_120_roots_c1, V6=XY6.continue_120_roots_xy_v6, V7=XY6.continue_120_roots_xy_v6, Y0=kit_small_y.continue_108_near)
    G.Kd = t.kd; k, c1, c2, r1, r2 = t.leaves[i]; rts = polished(t, i); par = (None, None, rts)
    C1.continue_120_roots_c1 = lambda ch, a, b, c, d, p: p; XY6.continue_120_roots_xy_v6 = lambda a, b, c, d, p: p
    if not hasattr(XY6, "whole_number_fit"): XY6.whole_number_fit = XY6.fit_sC_xy_v6_newton
    XY6.fit_sC_xy_v6_newton = (lambda bm, rt: None) if t.fit == "floating" else XY6.whole_number_fit
    if t.kit in ("XT", "XY"): r = C1.try_certify_c1_box((t.chart, c1, c2, r1, r2, t.kd, par))
    elif t.kit == "XTR":
        import kit_first_reduced as HR
        HR.continue_120_roots_c1 = C1.continue_120_roots_c1; r = HR.try_certify_c1_box((t.chart, c1, c2, r1, r2, t.kd, par))
    elif t.kit == "V6": r = XY6.try_certify_c1_xy_v6_box((c1, c2, r1, r2, t.kd, par))
    elif t.kit == "V7": r = V7.try_certify_c1_xy_v7_box((c1, c2, r1, r2, t.kd, par))
    else:
        import kit_small_y as Y0
        Y0.continue_108_near = lambda a, b, c, d, p: p; r = Y0.try_certify_y0_box((c1, c2, r1, r2, t.kd, par))
    if r[0] is None: raise RuntimeError("%s box %d: %s" % (t.pre, i, r[1]))
    return r[0]
def data(t, i):
    import common as E, kit_first as C1, kit_six as XY6, kit_seven as V7
    c = certificate(t, i); K = t.K; tk = E.fmt_tk_c; bc = c["bc"]; d = t.d
    o = ["import " + K["ops"], "import %s_Anc" % t.pre, "namespace %s.L%d" % (t.ns, i), "%s %s %s" % (K["od"], K["ons"], t.ns), "%s x0 : Pt := %s" % (d, E.fmt_pt_c(c["x0_pt"])), "%s y0 : Pt := %s" % (d, E.fmt_pt_c(c["y0_pt"])),
         "%s dx : Nat := %d" % (d, c["dx"]), "%s dy : Nat := %d" % (d, c["dy"]), "%s bc : %s := %s.mk %s" % (d, K["bc"], K["bc"], " ".join(tk(bc[q]) for q in (("invDen", "invS") if t.chart == "XT" else ("invDen", "invS", "invX")))),
         "%s dc : %s := %s" % (d, K["dc"], E.fmt_d9_c(c["dc"]) if K["dc"] == "Degen9Cert" else XY6.fmt_d9_xy_v6(c["dc"]))]
    if t.kit == "Y0":
        import kit_small_y as Y0
        o += ["%s n%d : Y0ClassCert := %s" % (d, j, Y0.fmt_y0_cls(x)) for j, x in enumerate(c["near"])] + ["%s f%d : Y0ClassCert := %s" % (d, j, Y0.fmt_y0_cls(x)) for j, x in enumerate(c["far"])]
        o += ["%s near%d : List Y0ClassCert := [%s]" % (d, j, ", ".join("n%d" % q for q in range(27 * j, 27 * j + 27))) for j in range(4)] + ["%s nearAll : List Y0ClassCert := near0 ++ near1 ++ near2 ++ near3" % d, "%s farAll : List Y0ClassCert := [%s]" % (d, ", ".join("f%d" % q for q in range(12)))]
    else:
        L = c["quad"] + c["other"] if c.get("kind") == "S120Q" else c["classes"]; n = len(L); L4 = c.get("kind") == "S120Q"
        if t.kit == "XTR": import kit_first_reduced as HR
        w = V7.fmt_cls_v7 if t.kit == "V7" else (lambda x: HR.fmt_c1_cls("XT", x)) if t.kit == "XTR" else (lambda x: C1.fmt_c1_cls(t.chart, x)); o += ["%s c%d : %s := %s" % (d, j, K["cls"], w(x)) for j, x in enumerate(L)]
        R = [(0, 4)] + [(a, min(120, a + CHUNK)) for a in range(4, 120, CHUNK)] if L4 else [(a, min(n, a + CHUNK)) for a in range(0, n, CHUNK)]
        o += ["%s cls%d : List %s := [%s]" % (d, j, K["cls"], ", ".join("c%d" % q for q in range(a, b))) for j, (a, b) in enumerate(R)]; al = lambda a: " ++ ".join("cls%d" % j for j in range(a, len(R)))
        o += ["%s quadList : List %s := cls0" % (d, K["cls"]), "%s otherList : List %s := %s" % (d, K["cls"], al(1)), "%s clsAll : List %s := quadList ++ otherList" % (d, K["cls"])] if L4 else ["%s clsAll : List %s := %s" % (d, K["cls"], al(0))]
        if c.get("kind") == "F2":
            f = c["fc"]; o += ["%s ia%d : TK := %s" % (d, j, tk(x)) for j, x in enumerate(f["invAncs"])] + ["%s invAncsList : List TK := [%s]" % (d, ", ".join("ia%d" % j for j in range(len(f["invAncs"]))))]; lv = []; s = V7.fmt_sbox_tree_v7(f["stree"], lv)
            o += lv + ["%s stree : SBoxTreeV7 := %s" % (d, s), "%s fc : Fold2XYV7Cert := Fold2XYV7Cert.mk invAncsList %s %d stree" % (d, tk(f["invI"]), f["radCl"])]
    return o + ["end %s.L%d" % (t.ns, i), ""]
def text(t, module):
    r = module[len(t.pre) + 1:]
    if r == "Anc": o = base(t)
    elif r == "Final": o = final(t)
    else: i, q = r[1:].split("_"); i = int(i); o = data(t, i) if q == "D" else check(t, i, q)
    return "\n".join(o)
def write(m, out, t=None):
    s = text(t or find(m), m)
    with open(os.path.join(out, m + ".lean"), "w") as f: f.write(s)
def main():
    a = sys.argv[1:]
    if a == ["--list"]: [print(m) for t in tiles() for m in t.names()]; return
    if a[0] == "--tile":
        t = find(a[1] + "_"); L = list(t.names()); os.makedirs(a[2], exist_ok=True)
        if len(a) > 3:
            from concurrent.futures import ProcessPoolExecutor
            with ProcessPoolExecutor(int(a[3])) as ex: [None for _ in ex.map(write, L, [a[2]] * len(L))]
        else: [write(m, a[2], t) for m in L]
    else: t = find(a[0]); assert a[0] in set(t.names()), "no such file: " + a[0]; os.makedirs(a[1], exist_ok=True); write(a[0], a[1], t)
if __name__ == "__main__": main()
