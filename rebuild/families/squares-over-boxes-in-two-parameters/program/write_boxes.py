#!/usr/bin/env python3
"""write_boxes.py MODULE OUT      the Lean text of one module; for a module of a box all files of that box are written (some seconds to an hour)
write_boxes.py --tile NAME OUT    all texts of a tile, one process a box (env WORKERS, default: all processors)
write_boxes.py --all OUT          all texts
write_boxes.py --boxes            the boxes: tile, path, centre, half width, settings, number of files P

A tile is a box of half width 1/32 in the parameters (x, y), centre (-i/32, j/32).  data/tiles.tsv keeps how each tile was cut:
name | form of its closing text | tree.  A tree is  (abcd) = cut in four, in the order (x-, y-), (x-, y+), (x+, y-), (x+, y+);  a small letter with a number behind it =
a box that is covered by squares, the letter names the settings (data/settings.tsv), the number says how many files P it has;  X<name>; = a box that files of another
family cover;  K1, K2 = a box in a corner that a theorem of the library covers;  - = not used (then the tile has no closing text).  The path of a box, which stands in the names of its files, is the row of its places 0 .. 3 (r = the whole tile).

data/settings.tsv: letter | words | number of boxes.  The words:  edition = the search (squares1 .. squares16; 17 = pieces with squares16);  order = degree of the polynomials;  end2, phase, rule = 1 when a later test or
rule of the search is used;  cuts, squares = how often the box and a square may be cut;  radius = where the second chart begins (two words: one for each orientation);  wpieces = half width 1/2^wpieces of the pieces in the second chart;  leaves = squares in a file P
(240 when not said);  last = 1: one more test where nothing else works;  ends = the discs round the end s = 0 for both orientations;  nolimit = 1: Lean's time limit is lifted in the file F;  fused = 1: |z| with the last digits of
a newer C library (hypot_glibc.py)."""
import concurrent.futures, importlib, os, re, shutil, subprocess, sys, tempfile
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); SIGNS = ((-1, -1), (-1, 1), (1, -1), (1, 1))
RADII = ((6, 32, 1), (6, 32, 1), (5, 32, 1), (4, 32, 1), (3, 32, 1), (2, 32, 3), (3, 64, 3), (1, 32, 3), (1, 64, 3))      # radius of the disc round the end s = 0, and how often the box may be cut for it
FAR = ((1, 128, 4), (1, 256, 4), (1, 512, 4))


def table(name):
    with open(os.path.join(BASE, "data", name)) as f: return [l.rstrip("\n").split("\t") for l in f if l.strip() and not l.startswith("#")]


def settings(): return {r[0]: dict(z.split("=") for z in r[1].split()) for r in table("settings.tsv")}


class Tile:
    def __init__(s, row):
        s.name, s.form, s.word = row; i, j = map(int, re.fullmatch(r"XYD_xM(\d+)_yP(\d+)_h5", s.name).groups()); s.short = s.name[4:-3]; s.at = (F(-i, 32), F(j, 32), F(1, 32)); s.boxes = {}; pos = [0]
        def tree(p, x, y, h):
            c = s.word[pos[0]]
            if c == "(":
                pos[0] += 1; q = h / 2; t = ("cut", p, x, y, h, [tree(p + str(n), x + a * q, y + b * q, q) for n, (a, b) in enumerate(SIGNS)]); assert s.word[pos[0]] == ")"; pos[0] += 1; return t
            if c == "X": e = s.word.index(";", pos[0]); n = s.word[pos[0] + 1:e]; pos[0] = e + 1; return ("other", p, x, y, h, n)
            if c == "-": pos[0] += 1; return ("none", p, x, y, h, None)
            if c == "K": n = s.word[pos[0] + 1]; pos[0] += 2; return ("corner", p, x, y, h, n)
            m = re.compile(r"([a-z])([0-9]+)").match(s.word, pos[0]); pos[0] = m.end(); s.boxes[p or "r"] = (x, y, h, m[1], int(m[2])); return ("own", p, x, y, h, None)
        s.tree = tree("", *s.at); assert pos[0] == len(s.word)


def tiles(): return [Tile(r) for r in table("tiles.tsv")]


# ------------------------------------------------------------------ one box
def stored(tile, path, out):
    """three files of the first days were written by an earlier state of the programs; they are kept as they are"""
    for fn in os.listdir(os.path.join(BASE, "data", "stored")):
        if fn.startswith("%s_%s_" % (tile.name, path)): shutil.copyfile(os.path.join(BASE, "data", "stored", fn), os.path.join(out, fn))


def box_texts(tile, path, out, workers=1, other=None):
    x, y, h, letter, _ = tile.boxes[path]; o = settings()[letter] if other is None else dict(z.split("=") for z in other.split()); e = 0
    while F(1, 2 ** e) != h: e += 1
    if o["edition"] == "stored": return stored(tile, path, out)
    env = dict(XYD_KD=o["order"], XYD_END2=o.get("end2", "1"), XYD_PH=o.get("phase", "1"), XYD_RULE=o.get("rule", "0"), XYD_FUSED=o.get("fused", "0")); os.environ.update(env); sys.path.insert(0, HERE)      # the writers read their settings when they are loaded
    if o["edition"] == "17":
        import pieces
        pieces.texts((x, y, e), RADII + FAR, "%s_%s" % (tile.name, path), out, o, workers); return finish(tile, path, out, o)
    E = importlib.import_module("squares" + o["edition"]); X = importlib.import_module("texts" + o["edition"])
    maxb, maxs = int(o.get("cuts", "10")), int(o.get("squares", "13")); radii = RADII + (FAR if o["edition"] in ("13", "16") else ())

    class Search(E.Search):
        def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
            sp = split
            if sp == "B" and db >= s.maxb: sp = "S"
            if sp == "S" and ds >= maxs: sp = "B"
            if sp == "B" and db >= s.maxb: raise RuntimeError("the search does not close at %s %s %s" % (tag, box[0], box[1]))
            return E.Search.split(s, run, box, z, h, db, ds, split, why, tag, maxs)
    box = (x, y, e); bx = E.Boxes(); sides = {}; ends = o.get("ends", "").split("/")
    for sw in (0, 1):
        for n, d, mb in ([tuple(map(int, ends[sw].split(",")))] if len(ends) > 1 else radii):
            R0 = E.T * n // d; et = E.end_tree(bx, box, sw, R0, 0, mb)
            if not E.has_fail(et): break
        else: raise RuntimeError("no disc round the end")
        S = Search(bx, sw, R0, max(0, maxb - e), maxs, "0.67"); S.start(box); sides[sw] = (S, et)
    mod = "%s_%s" % (tile.name, path); more = (30, int(o["leaves"])) if "leaves" in o else (); X.emit(box, bx, sides, R0, mod, out, *more)
    finish(tile, path, out, o)


def finish(tile, path, out, o):
    stored(tile, path, out)
    if o.get("nolimit") == "1":                                              # closing text of a large box: Lean's time limit is lifted
        f = os.path.join(out, "%s_%s_F.lean" % (tile.name, path)); L = open(f).read().split("\n"); i = next(i for i, z in enumerate(L) if i > 0 and not z.startswith("import ")); L.insert(i, "set_option maxHeartbeats 0"); open(f, "w").write("\n".join(L))


def box_files(tile, path, out, workers=1, other=None):
    """the files of a box are written in a place of their own and then renamed: several calls may write into the same OUT"""
    os.makedirs(out, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        box_texts(tile, path, tmp, workers, other)
        for fn in sorted(os.listdir(tmp)):
            if fn.endswith(".lean"): os.replace(os.path.join(tmp, fn), os.path.join(out, fn))


# ------------------------------------------------------------------ the closing text of a tile
def tile_text(t):
    real = lambda q: "(%d / %d : Real)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d : Real)" % q.numerator
    plain = lambda q: "(%d / %d)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d)" % q.numerator
    num5 = " ".join(["(by norm_num)"] * 5); num4 = " ".join(["(by norm_num)"] * 4); imps = []; defs = []; corner = [False]; fr = real if t.form == "A" else plain
    def go(z):
        kind, p, x, y, h, v = z
        if kind == "own": m = "%s_%s" % (t.name, p or "r"); imps.append(m + "_F"); return "TTRRow5.XYD.%s.box" % m
        if kind == "other": imps.append("C41C1XYV7_%s_Final" % v); return "(bcCast Smale6AllMasses.C41C1XYV7_%s.Final.tile_%s_covered %s)" % (v, v, num4)
        if kind == "corner": corner[0] = True; return "(TTRRow5.CN.corner_box%s (cx := %s) (cy := %s) (h := %s) %s)" % ("" if v == "1" else "'", fr(x), fr(y), fr(h), num5)
        q = h / 2; ch = [go(c) for c in v]; head = "(bc_boxes (r2 := %s) (x0 := %s) (x1 := %s) (y0 := %s) (y1 := %s) %s" % (fr(q), fr(x - q), fr(x + q), fr(y - q), fr(y + q), num5)
        if t.form == "A": return head + " " + " ".join(ch) + ")"
        s = head + "\n    " + "\n    ".join(ch) + ")"
        if p == "": return s
        defs.append("theorem n%s : BoxCovered1 C1Chart.XY %s %s %s %s :=\n  %s\n" % (p, fr(x), fr(y), fr(h), fr(h), s)); return "n" + p
    top = go(t.tree); L = ["import " + m for m in ["TTRRow5.XYD.MainV2"] + (["TTRRow5.CN.LinkV2"] if corner[0] else []) + imps]; x, y, _ = t.at
    L += ["", "set_option autoImplicit false", "", "namespace TTRRow5.XYD.%s" % t.name, "", "open TTRRow5.XYD R147KTTRW.C1NKB", ""]
    if t.form == "B":
        L += ["/-- change of the numerals of a box -/", "theorem bcCast {a b r s a' b' r' s' : Real} (h : BoxCovered1 C1Chart.XY a b r s) (ha : a = a') (hb : b = b') (hr : r = r') (hs : s = s') : BoxCovered1 C1Chart.XY a' b' r' s' := by", "  subst ha hb hr hs; exact h", ""] + (defs or [""])
    L += ["theorem tile_C1XY_%s_h5_covered : BoxCovered1 C1Chart.XY %s %s (1 / 32) (1 / 32) :=" % (t.short, fr(x), fr(y)), "  " + top, "", "end TTRRow5.XYD.%s" % t.name, "", "#print axioms TTRRow5.XYD.%s.tile_C1XY_%s_h5_covered" % (t.name, t.short)]
    return "\n".join(L) + "\n"


def tile_file(t, out):
    f = os.path.join(out, t.name + ".lean"); part = "%s.%d.part" % (f, os.getpid())
    with open(part, "w") as h: h.write(tile_text(t))
    os.replace(part, f)


def one(a):
    p = subprocess.run([sys.executable, "-B", os.path.abspath(__file__), "--box"] + a, capture_output=True, text=True); return a, p.returncode, p.stderr.strip()[-300:]


def many(todo, out):
    os.makedirs(out, exist_ok=True); jobs = []
    for t in todo:
        if t.form != "-": tile_file(t, out)
        jobs += [(n, [t.name, p, out]) for p, (_, _, _, _, n) in t.boxes.items()]
    bad = 0
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("WORKERS", "0")) or os.cpu_count() or 1) as ex:
        for a, rc, err in ex.map(one, [a for _, a in sorted(jobs, key=lambda z: -z[0])]):
            if rc: bad += 1; print("FAULT", a[0], a[1], err)
    print("%d boxes, %d faults" % (len(jobs), bad)); sys.exit(1 if bad else 0)


def main():
    a = sys.argv[1:]
    if a == ["--boxes"]:
        for t in tiles():
            for p, (x, y, h, c, n) in t.boxes.items(): print("%s\t%s\t%s\t%s\t%s\t%s\t%d" % (t.name, p, x, y, h, c, n))
    elif a[:1] == ["--box"] and len(a) in (4, 5): box_files(next(t for t in tiles() if t.name == a[1]), a[2], a[3], 1, *a[4:])      # a fifth word: other settings (for tries)
    elif a[:1] == ["--tile"] and len(a) == 3: many([t for t in tiles() if t.name == a[1]] or sys.exit("no such tile"), a[2])
    elif a[:1] == ["--all"] and len(a) == 2: many(tiles(), a[1])
    elif len(a) == 2:
        q = re.fullmatch(r"(XYD_xM\d+_yP\d+_h5)(?:_(r|[0-3]+)_(B|F|P\d+))?", a[0]); t = q and next((t for t in tiles() if t.name == q[1]), None)
        if not t or q[2] and q[2] not in t.boxes: sys.exit("not a module of this folder: " + a[0])
        os.makedirs(a[1], exist_ok=True); f = os.path.join(a[1], a[0] + ".lean")
        if os.path.exists(f): return print("stands there already: " + a[0])
        if q[2]: box_files(t, q[2], a[1], int(os.environ.get("WORKERS", "0")) or os.cpu_count() or 1)
        elif t.form != "-": tile_file(t, a[1])
        if not os.path.exists(f): sys.exit("this box has no such module: " + a[0])
    else: sys.exit(__doc__)


if __name__ == "__main__": main()
