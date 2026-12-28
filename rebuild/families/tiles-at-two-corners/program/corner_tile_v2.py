import sys, os, json
from fractions import Fraction as F
root = sys.argv[1]; out = os.path.join(root, "tiles"); os.makedirs(out, exist_ok=True)
fr = lambda q: "(%d / %d : Real)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d : Real)" % q.numerator
def term(t, x, y, h, imps, path="", over=None):
    if over and path in over:
        p = json.load(open(os.path.join(root, over[path], "plan.json"))); assert (F(p["root"][0]), F(p["root"][1]), p["root"][2]) == (x, y, h), (path, x, y, h, p["root"]); t = p["tree"]; over = None
    if t[0] == "box": imps.append(t[1] + "_F"); return t[1] + ".box"
    if t[0] == "open": raise SystemExit("OPEN box %s %s" % (path, t[1]))
    q = F(1, 2 ** (h + 1)); ch = [term(c, x + a * q, y + b * q, h + 1, imps, path + str(k), over) for k, (c, (a, b)) in enumerate(zip(t[1], ((-1, -1), (-1, 1), (1, -1), (1, 1))))]
    return "(bc_boxes (r2 := %s) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) %s)" % (fr(q), fr(x - q), fr(x + q), fr(y - q), fr(y + q), " ".join(ch))
def load(n, over=None):
    p = json.load(open(os.path.join(root, n, "plan.json"))); x, y, h = F(p["root"][0]), F(p["root"][1]), p["root"][2]; imps = []; return term(p["tree"], x, y, h, imps, "", over), x, y, h, imps
HD = "\nset_option autoImplicit false\n\nnamespace %s\n\nopen TTRRow5.XYD R147KTTRW.C1NKB\n\n"
def put(name, imports, body, th):
    open(os.path.join(out, name + ".lean"), "w").write("\n".join("import " + i for i in imports) + "\n" + HD % name + "set_option maxRecDepth 100000 in\n" + body + "\n\nend %s\n\n#print axioms %s.%s\n" % (name, name, th))
for name, n, th in (("NPGC1RT_XY31", "xM31_yP31", "tile_C1XY_xM31_yP31_h5_covered"), ("NPGC1RT_XY33", "xM31_yP33", "piece")):
    t, x, y, h, imps = load(n, {p: "d1y%s_%s" % (n[-2:], p) for p in ("00", "01", "10", "11")}); put(name, ["TTRRow5.XYD.MainV2"] + imps, "theorem %s : BoxCovered1 C1Chart.XY %s %s (1 / 32) (1 / 32) :=\n  %s" % (th, fr(x), fr(y), t), th)
imps = []; args = []
for i in range(8):
    t, x, y, h, im = load(("d1row%d" if i < 2 else "row%d") % i); imps += im; k = 255 - 2 * i; assert x == F(-k, 256) and y == F(273, 256) and h == 8
    args.append("(by\n    have h : BoxCovered1 C1Chart.XY (-%d / 256) (273 / 256) (1 / 256) (1 / 256) := %s\n    have e : (-%d / 256 : Real) = -(%d / 256) := by norm_num\n    rwa [e] at h)" % (k, t, k, k))
put("NPGC1RT_Row", ["TTRRow5.XYD.MainV2", "NPGC1R.CStripV1"] + imps, "theorem row : BoxCovered1 C1Chart.XY (-31 / 32) (273 / 256) (1 / 32) (1 / 256) :=\n  NPGC1R.CStrip.row_cover " + "\n    ".join(args), "row")
th = "tile_C1XTp_xM31_tP31_h5_covered"
put("NPGC1RT_XT31", ["NPGC1R.CStripV1", "NPGC1RT_XY33", "NPGC1RT_Row"], "theorem %s : BoxCovered1 C1Chart.XT (-31 / 32) (31 / 32) (1 / 32) (1 / 32) :=\n  NPGC1R.CStrip.xt_of_xy NPGC1RT_XY33.piece NPGC1RT_Row.row" % th, th)
print("TILES written", sorted(os.listdir(out)))
