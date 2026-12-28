import os
from fractions import Fraction as F
import xyd_emit_rp5 as D, corner_text_v4 as X
E, T, U = D.E, D.T, X.U
fr, flit, cps = X.fr, X.flit, X.cps
class Text(X.Text):
    def based(s, box):
        if box not in s.bd: c = s.bx.getD(box, s.sw)[1]; n = "b%d" % len(s.bd); s.bd[box] = n; s.defs.append(("def %s : BaseD := BaseD.mk %s %s" % (n, X.finv(c["cd"]), X.finv(c["cS"])), n))
        return s.bd[box]
    def kids(s, bs, ts, free): return " ".join("Tz.bN" if t[0] in free else s.based(b) for b, t in zip(bs, ts))
    def treed(s, t):
        k = t[0]
        if k == "dom": return "Tz.D"
        if k == "out": return "Tz.O"
        if k == "skip": return "Tz.Z"
        if k == "V": assert all(x % U == 0 for x in t[1]); return "(Tz.V %s %s)" % (" ".join(str(x // U) for x in t[1]), X.fkill(t[2]))
        if k == "br": return "(Tz.L %s %s)" % (X.fcand(t[1]), " ".join(X.fkx(q) for q in t[2]))
        if k == "S": return "(Tz.S %s)" % " ".join(s.treed(x) for x in t[1])
        assert k == "B"; return "(TreeR.B %s %s)" % (s.kids(t[1], t[2], ("dom",)), " ".join(s.treed(x) for x in t[2]))
    def treee(s, t):
        k = t[0]
        if k == "dom": return "EndTR.dom"
        if k == "lem": return "EndTR.lem"
        if k == "leaf":
            fk = lambda n, xs: "(%s.mk %s)" % (n, " ".join(map(str, xs))); return "(EndTR.leaf %s %s %s %s)" % (X.fcand(t[1]), fk("EndP", t[2]), fk("EndR", t[3][0]), fk("EndR", t[3][1]))
        assert k == "B"; return "(EndTR.B %s %s)" % (s.kids(t[1], t[2], ("dom", "lem")), " ".join(s.treee(x) for x in t[2]))
def emit(box, bx, sw, S, et, mod, out, nleaf=100, nmod=400):
    x, y, hx = box; b = "true" if sw else "false"; s3h = E.G.SQRT3_HALF; HD = "import %s\n\nset_option autoImplicit false\nset_option maxHeartbeats 0\n\nnamespace " + mod + "\n\nopen TTR41CX.T1 Smale6AllMasses.C41PfaffTreeOps TTRFar1.CL2 TTRRow5.XYD TTRRow5.XYD.Tx NPGC1R.RP4\n\n"
    items = []; ex = {}; tx = Text(bx, box, sw, ""); com = "64 3 %d %d %d" % (E.Kd, s3h, S.R0); cnt = [0]; pre = lambda bb: "%s %s %s %d" % (b, flit(E.pt_of(bb[0])), flit(E.pt_of(bb[1])), T >> bb[2])
    def exn(q):
        if q not in ex: ex[q] = "e%d" % len(ex)
        return ex[q]
    def part(t, bb, zt, h):
        n = "s%d" % cnt[0]; cnt[0] += 1; txt = tx.treed(t); B0 = tx.based(bb)
        items.append(("def %s_t : TreeR := %s" % (n, txt), "theorem %s : checkPartR %s %d %s %s %s %d %s_t = true := by decide +kernel" % (n, com, S.R1, pre(bb), B0, zt, h, n), E.leaves(t))); return "(sqSR_of_check hP hq %s %s %s)" % (exn(bb[0]), exn(bb[1]), n)
    def go(t, bb, zt, h):
        if t[0] == "dom": return "(sqSR_dom (x0 := %s) (y0 := %s) %s %s (by decide +kernel))" % (flit(E.pt_of(bb[0])), flit(E.pt_of(bb[1])), exn(bb[0]), exn(bb[1]))
        if t[0] not in ("S", "B") or E.leaves(t) <= nleaf: return part(t, bb, zt, h)
        if t[0] == "S": h2 = h // 2; return "(sqSR_split (h2 := %d) (by decide) %s)" % (h2, " ".join(go(t[1][j], bb, "(ptSh %s %s %s %d)" % (zt, ("false", "false", "true", "true")[j], ("false", "true", "false", "true")[j], h2), h2) for j in range(4)))
        q = F(1, 2 ** (bb[2] + 1)); return "(sqSR_boxes (r2 := %d) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) %s)" % (T >> (bb[2] + 1), fr(bb[0] - q), fr(bb[0] + q), fr(bb[1] - q), fr(bb[1] + q), " ".join(go(c, b2, zt, h) for b2, c in zip(t[1], t[2])))
    b0 = tx.based(box); exn(x); exn(y); items.append(("def oe : EndTR := %s" % tx.treee(et), "theorem oe_ok : checkEndPartR %s %s %s oe = true := by decide +kernel" % (com, pre(box), b0), 1))
    q = [go(S.S[i], box, flit(cps(S.sq[i][0])), S.sq[i][1]) for i in (0, 1)]; mods = []; cur = []; nl = 0
    for it in items:
        if cur and nl + it[2] > nmod: mods.append(cur); cur = []; nl = 0
        cur.append(it); nl += it[2]
    if cur: mods.append(cur)
    END = "\n\nend %s\n" % mod; open(os.path.join(out, "%s_B.lean" % mod), "w").write(HD % "NPGC1R.RPOpsV4" + "\n".join(d for d, _ in tx.defs) + END)
    for k, m in enumerate(mods): open(os.path.join(out, "%s_P%d.lean" % (mod, k)), "w").write(HD % (mod + "_B") + "\n\n".join("set_option maxRecDepth 200000 in\n" + it[0] + "\n\nset_option maxRecDepth 200000 in\n" + it[1] for it in m) + END)
    f = ["import NPGC1R.RPMainV4"] + ["import %s_P%d" % (mod, k) for k in range(len(mods))] + ["", "set_option autoImplicit false", "", "namespace %s" % mod, "", "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffSoundANKB TTRFar1.CL2 TTRRow5.XYD NPGC1R.RP4", "", "noncomputable section", ""]
    f.append("theorem hP : 4 <= 64 := by decide"); f.append("theorem hq : checkSqrt3Half 64 %d = true := by decide +kernel" % s3h); r = T >> hx
    for v, n in ex.items(): f.append("theorem %s : Pt.val 64 %s = ((%s : Real) : Complex) := by rw [val_re]; congr 1; norm_num" % (n, flit(E.pt_of(v)), fr(v)))
    f.append("set_option maxRecDepth 100000 in\ntheorem side0 : SideOKR %s %s %s ((%d : Nat) / 2 ^ 64) := by\n  refine side_ofR (P := 64) (R0 := %d) (R1 := %d) (H := %d) (by decide +kernel) (by decide +kernel) (endOKR_of_check hP hq %s %s oe_ok) ?_ ?_\n  · exact %s\n  · exact %s" % (b, fr(x), fr(y), r, S.R0, S.R1, T // 2, ex[x], ex[y], q[0], q[1]))
    f.append("theorem side : SideOKR %s %s %s (1 / %d) := by\n  have h := side0\n  have e : ((%d : Nat) : Real) / 2 ^ 64 = 1 / %d := by norm_num\n  rwa [e] at h" % (b, fr(x), fr(y), 2 ** hx, r, 2 ** hx))
    f += ["", "end", "", "end %s" % mod, "", "#print axioms %s.side" % mod]; open(os.path.join(out, "%s_F.lean" % mod), "w").write("\n".join(f) + "\n")
    return dict(parts=len(items), mods=len(mods), leaves=sum(it[2] for it in items), maxpart=max(it[2] for it in items))
def tile(leafs, out, name="NPGC1RT_XTm31"):
    imps = []; SIG = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    def go(sw, p, x, y, h):
        if p in leafs[sw]: imps.append(leafs[sw][p] + "_F"); return leafs[sw][p] + ".side"
        q = F(1, 2 ** h); lo = max(x - q, 0)
        if lo >= F(1, 8): return "(side_outR (by norm_num))"
        if 17 * lo * max(y - q, 0) > 1: return "(side_outx (by norm_num) (by norm_num) (by norm_num))"
        if 255 * lo * max(1 - y - q, 0) > 16: return "(side_outy (by norm_num) (by norm_num) (by norm_num))"
        assert h < 11, ("open", sw, p); d = q / 2; return "(side_boxes (r2 := %s) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n  %s)" % (fr(d), fr(x - d), fr(x + d), fr(y - d), fr(y + d), "\n  ".join(go(sw, p + str(j), x + a * d, y + c * d, h + 1) for j, (a, c) in enumerate(SIG)))
    ts = [go(sw, "", F(1, 2), F(1, 2), 1) for sw in (0, 1)]; th = "tile_C1XTm_xM31_tM31_h5_covered"
    body = "\n".join("set_option maxRecDepth 100000 in\ntheorem side_%s : SideOKR %s (1 / 2) (1 / 2) (1 / 2) :=\n  %s\n" % ("q" if sw else "o", "true" if sw else "false", ts[sw]) for sw in (0, 1))
    open(os.path.join(out, name + ".lean"), "w").write("\n".join(["import NPGC1R.RPMainV4"] + ["import " + i for i in imps]) + "\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen NPGC1R.RP4 R147KTTRW.C1NKB\n\n%s\n/-- the corner tile `x` in `[-1, -15/16]`, `t = 1/y` in `[-1, -15/16]` of cell 41, Case 1 -/\ntheorem %s : BoxCovered1 C1Chart.XT (-31 / 32) (-31 / 32) (1 / 32) (1 / 32) :=\n  tile_of_sides side_o side_q\n\nend %s\n\n#print axioms %s.%s\n" % (name, body, th, name, name, th)); return imps
