import sys, os, time
from fractions import Fraction as F
import xyd_emit_c2 as E
T, U = E.T, E.UNIT
def fpt(p):
    x, y = p[0] - p[1], p[2] - p[3]; assert x % U == 0 and y % U == 0; return "(%s %d %d)" % ("abcd"[(2 if x < 0 else 0) + (1 if y < 0 else 0)], abs(x) // U, abs(y) // U)
def frp(p): x = p[0] - p[1]; assert x % U == 0 and p[2] == p[3]; return "(%s %d)" % ("n" if x < 0 else "p", abs(x) // U)
Z4 = (0, 0, 0, 0)
def pad(co, K): co = [list(r) for r in co] + [[]] * (K + 1 - len(co)); return [r + [Z4] * (j + 1 - len(r)) for j, r in enumerate(co)]
def fcand(f):
    co = pad(f[0], E.Kd); assert len(co) == E.Kd + 1 and len(f[1]) <= 1 and E.Kd in (1, 2); return "(%s " % {1: "j", 2: "k"}[E.Kd] + " ".join(fpt(q) for r in co for q in r) + " " + fpt(f[1][0] if f[1] else Z4) + ")"
def finv(f): co = pad(f[0], 3); assert len(co) == 4 and not f[1]; return "(i " + " ".join(frp(q) for r in co for q in r) + ")"
def fkx(k):
    sc, ty, xs = k
    if ty == "P1": xs = xs[:3] + xs[4:]
    if ty in ("P1", "P2"):
        if sc == "s": assert all(x % U == 0 for x in xs); return "(Ty.%s %s)" % (ty, " ".join(str(x // U) for x in xs))
        return "(KillX.%s %s)" % (ty, " ".join(map(str, xs)))
    if sc == "s": assert all(x % U == 0 for x in xs); return "(Ty.%s %s)" % (ty, " ".join(str(x // U) for x in xs))
    return "(KillX.K (KillT.%s %s))" % (ty, " ".join(map(str, xs)))
def fkill(k):
    sc, ty, xs = k
    if sc == "s": assert all(x % U == 0 for x in xs); return "(K%s %s)" % (ty, " ".join(str(x // U) for x in xs))
    return "(KillT.%s %s)" % (ty, " ".join(map(str, xs)))
class Text:
    def __init__(s, bx, box, sw, nm): s.bx, s.box, s.sw, s.nm = bx, box, sw, nm; s.bd, s.bw = {}, {}; s.defs = []
    def based(s, box):
        if box not in s.bd: c = s.bx.getD(box, s.sw)[1]; n = "%sb%d" % (s.nm, len(s.bd)); s.bd[box] = n; s.defs.append(("def %s : BaseD := BaseD.mk %s %s" % (n, finv(c["cd"]), finv(c["cS"])), n))
        return s.bd[box]
    def basew(s, box):
        if box not in s.bw: c = s.bx.getW(box, s.sw)[1]; n = "%sw%d" % (s.nm, len(s.bw)); s.bw[box] = n; s.defs.append(("def %s : BaseW := BaseW.mk (BaseD.mk %s %s) %s %s" % (n, finv(c["cd"]), finv(c["cS"]), finv(c["cX"]), finv(c["cG"])), n))
        return s.bw[box]
    def treed(s, t):
        if t[0] == "out": return "Ty.O"
        if t[0] == "skip": return "Ty.Z"
        if t[0] == "V": assert all(x % U == 0 for x in t[1]); return "(Ty.V %s %s)" % (" ".join(str(x // U) for x in t[1]), fkill(t[2]))
        if t[0] == "br": return "(Ty.L %s %s)" % (fcand(t[1]), " ".join(fkx(k) for k in t[2]))
        if t[0] == "S": return "(Ty.S %s)" % " ".join(s.treed(x) for x in t[1])
        assert t[0] == "B"; return "(TreeX.B %s %s)" % (" ".join(s.based(b) for b in t[1]), " ".join(s.treed(x) for x in t[2]))
    def treew(s, t):
        if t[0] == "out": return "Ty.P"
        if t[0] == "inn": return "Ty.Q"
        if t[0] == "br": return "(Ty.M %s %s)" % (fcand(t[1]), " ".join(fkx(k) for k in t[2]))
        if t[0] == "S": return "(Ty.T %s)" % " ".join(s.treew(x) for x in t[1])
        assert t[0] == "B"; return "(TreeY.B %s %s)" % (" ".join(s.basew(b) for b in t[1]), " ".join(s.treew(x) for x in t[2]))
    def treee(s, t):
        if t[0] == "leaf":
            fk = lambda n, xs: "(%s.mk %s)" % (n, " ".join(map(str, xs))); return "(EndT.leaf %s %s %s %s)" % (fcand(t[1]), fk("EndP", t[2]), fk("EndR", t[3][0]), fk("EndR", t[3][1]))
        assert t[0] == "B"; return "(EndT.B %s %s)" % (" ".join(s.based(b) for b in t[1]), " ".join(s.treee(x) for x in t[2]))
def flit(p): return "(Pt.mk %d %d %d %d)" % p
def cps(z): return (max(z[0], 0), max(-z[0], 0), max(z[1], 0), max(-z[1], 0))
def fr(q): return "(%d / %d : Real)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d : Real)" % q.numerator
def emit(box, bx, sides, strip, mod, out, nleaf=100, nmod=400):
    x, y, hx = box; HD = "import TTRRow5.XYD.TextV2\n\nset_option autoImplicit false\nset_option maxHeartbeats 0\n\nnamespace %s\n\nopen TTR41CX.T1 Smale6AllMasses.C41PfaffTreeOps TTRFar1.CL2 TTRRow5.XYD TTRRow5.XYD.Tx\n\n" % mod
    s3h = E.G.SQRT3_HALF; items = []; fin = []; ex = {}; bases = []
    def exn(q):
        if q not in ex: ex[q] = "e%d" % len(ex)
        return ex[q]
    for sw in (0, 1):
        S, et = sides[sw]; R0 = S.R0; b = "true" if sw else "false"; nm = "q" if sw else "o"; tx = Text(bx, box, sw, nm); com = "64 3 %d %d %d" % (E.Kd, s3h, R0); cnt = [0]
        pre = lambda bb: "%s %s %s %d" % (b, flit(E.pt_of(bb[0])), flit(E.pt_of(bb[1])), T >> bb[2])
        def part(ch, t, bb, zt, h):
            n = "%s%s%d" % (nm, ch.upper(), cnt[0]); cnt[0] += 1; txt = tx.treed(t) if ch == "s" else tx.treew(t); ty = "TreeX" if ch == "s" else "TreeY"; B0 = tx.based(bb) if ch == "s" else tx.basew(bb)
            st = "checkPartX %s %d %s %s %s %d %s_t = true" % (com, S.R1, pre(bb), B0, zt, h, n) if ch == "s" else "checkPartY 64 3 %d %d %d %s %s %s %d %s_t = true" % (E.Kd, s3h, S.R1, pre(bb), B0, zt, h, n)
            items.append(("def %s_t : %s := %s" % (n, ty, txt), "theorem %s : %s := by decide +kernel" % (n, st), E.leaves(t))); return "(%s hP hq %s %s %s)" % ("sqS_of_checkX" if ch == "s" else "sqW_of_checkY", exn(bb[0]), exn(bb[1]), n)
        def go(ch, t, bb, zt, h):
            if t[0] not in ("S", "B") or E.leaves(t) <= nleaf: return part(ch, t, bb, zt, h)
            k = "sqS" if ch == "s" else "sqW"
            if t[0] == "S": h2 = h // 2; return "(%s_split (h2 := %d) (by decide) %s)" % (k, h2, " ".join(go(ch, t[1][j], bb, "(ptSh %s %s %s %d)" % (zt, ("false", "false", "true", "true")[j], ("false", "true", "false", "true")[j], h2), h2) for j in range(4)))
            q = F(1, 2 ** (bb[2] + 1)); return "(%s_boxes (r2 := %d) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) %s)" % (k, T >> (bb[2] + 1), fr(bb[0] - q), fr(bb[0] + q), fr(bb[1] - q), fr(bb[1] + q), " ".join(go(ch, c, b2, zt, h) for b2, c in zip(t[1], t[2])))
        b0 = tx.based(box); q = {}
        if not strip[sw]: items.append(("def %se : EndT := %s" % (nm, tx.treee(et)), "theorem %se_ok : checkEndPart%s %s %s %s %se = true := by decide +kernel" % (nm, "2" if E.END2 else "", com, pre(box), b0, nm), 1))
        for ch, sq, tr in (("s", S.sq, S.S), ("w", S.wq, S.W)):
            if tr is not None:
                for i in (0, 1): q[(ch, i)] = go(ch, tr[i], box, flit(cps(sq[i][0])), sq[i][1])
        fin.append(dict(R0=S.R0, R1=S.R1, Wr=S.Wr, q=q)); bases += [d for d, _ in tx.defs]
    mods = []; cur = []; nl = 0
    for it in items:
        if cur and nl + it[2] > nmod: mods.append(cur); cur = []; nl = 0
        cur.append(it); nl += it[2]
    if cur: mods.append(cur)
    END = "\n\nend %s\n" % mod; open(os.path.join(out, "%s_B.lean" % mod), "w").write(HD + "\n".join(bases) + END)
    for k, m in enumerate(mods): open(os.path.join(out, "%s_P%d.lean" % (mod, k)), "w").write(HD.replace("import TTRRow5.XYD.TextV2", "import %s_B" % mod) + "\n\n".join("set_option maxRecDepth 200000 in\n" + it[0] + "\n\nset_option maxRecDepth 200000 in\n" + it[1] for it in m) + END)
    f = ["import TTRRow5.XYD.EndMainV2", "import TTRRow5.XYD.CellV4"] + (["import NPGC1R.CStripV3"] if any(strip) else []) + ["import %s_P%d" % (mod, k) for k in range(len(mods))] + ["", "set_option autoImplicit false", "", "namespace %s" % mod, "", "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffSoundANKB TTRFar1.CL2 TTRRow5.XYD R147KTTRW.C1NKB", "", "noncomputable section", ""]
    f.append("theorem hP : 0 < 64 := by decide"); f.append("theorem hq : checkSqrt3Half 64 %d = true := by decide +kernel" % s3h); exn(x); exn(y)
    for q, n in ex.items(): f.append("theorem %s : Pt.val 64 %s = ((%s : Real) : Complex) := by rw [val_re]; congr 1; norm_num" % (n, flit(E.pt_of(q)), fr(q)))
    for sw in (0, 1):
        rec = fin[sw]; nm = "q" if sw else "o"; b = "true" if sw else "false"; cn = abs(x if sw else y) * T; q = rec["q"]; r = T >> hx
        ee = "NPGC1R.CStrip.%s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)" % strip[sw] if strip[sw] else "endOK_of_check hP hq %s %s %se_ok" % (ex[x], ex[y], nm)
        f.append("set_option maxRecDepth 100000 in\ntheorem side%d : SideOK %s %s %s ((%d : Nat) / 2 ^ 64) := by\n  refine side_of (P := 64) (R0 := %d) (R1 := %d) (H := %d) (Hw := %d) (cn := %d) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (%s) ?_ ?_ ?_ ?_" % (sw, b, fr(x), fr(y), r, rec["R0"], rec["R1"], T // 2, rec["Wr"] * T // 2, cn, ee))
        f.append("  · norm_num [abs_of_pos, abs_of_neg]")
        for ch in ("s", "w"):
            for i in (0, 1): f.append("  · exact %s" % (q[(ch, i)] if (ch, i) in q else "(sqW_vac (by decide))"))
    f.append("theorem box : BoxCovered1 C1Chart.XY %s %s (1 / %d) (1 / %d) := by\n  have h := box_covered side0 side1\n  have e : ((%d : Nat) : Real) / 2 ^ 64 = 1 / %d := by norm_num\n  rwa [e] at h" % (fr(x), fr(y), 2 ** hx, 2 ** hx, r, 2 ** hx))
    f += ["", "end", "", "end %s" % mod, "", "#print axioms %s.box" % mod]; open(os.path.join(out, "%s_F.lean" % mod), "w").write("\n".join(f) + "\n")
    return dict(parts=len(items), mods=len(mods), leaves=sum(it[2] for it in items), maxpart=max(it[2] for it in items))
def tile_module(tile, cx, cy, tree, out, name):
    imps = []
    def go(t, x, y, h):
        if t[0] == "box": imps.append(t[1] + "_F"); return "TTRRow5.XYD.%s.box" % t[1]
        if t[0] == "ext": imps.append(t[1]); return t[2]
        q = F(1, 2 ** (h + 1)); ch = [go(c, x + a * q, y + c_ * q, h + 1) for c, (a, c_) in zip(t[1], ((-1, -1), (-1, 1), (1, -1), (1, 1)))]
        return "(bc_boxes (r2 := %s) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) %s)" % (fr(q), fr(x - q), fr(x + q), fr(y - q), fr(y + q), " ".join(ch))
    p = go(tree, cx, cy, 5); body = ["", "set_option autoImplicit false", "", "namespace %s" % name, "", "open TTRRow5.XYD R147KTTRW.C1NKB", "", "theorem tile_%s_covered : BoxCovered1 C1Chart.XY %s %s (1 / 32) (1 / 32) :=\n  %s" % (tile, fr(cx), fr(cy), p), "", "end %s" % name, "", "#print axioms TTRRow5.XYD.%s.tile_%s_covered" % (name, tile)]
    open(os.path.join(out, name + ".lean"), "w").write("\n".join(["import TTRRow5.XYD.MainV2"] + ["import %s" % i for i in imps] + body) + "\n")
