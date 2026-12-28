"""strip_print.py: the Lean texts of one box.

A box file says: every tree of the box passes the kernel test of its chart.  Small trees stand together in lists c<number>, one test a list; a larger tree is cut
along its splits into pieces s<number>_<path>, one test a piece, and joined again; a tree with more than LIMIT leaves goes over several part files and gets a
file of its own for its upper nodes.  Files: M<box>P<k> (parts), M<box>Q<number> (upper nodes of tree <number>), M<box> (all trees of the box)."""
import sys

CHART = {7: ("Smale6AllMasses.C143NonReal.CollarC.Box.LC7", "import C143ONRC.CollarBoxV1\n"),
         8: ("Smale6AllMasses.C143NonReal.CollarC.Box.LC8", "import C143ONRC.CollarBoxV1\n"),
         71: ("Smale6AllMasses.C143NonReal.CollarC.Fam71.LC71", "import C143ONRC.CollarFam71V1\n")}
FAST = {0: ("", ""), 1: ("import C143DS1PK.LeafP\n", "rw [\u2190 C143DS1PK.LC7P_funext]; "), 2: ("import C143DS1PK.LeafP2\n", "rw [\u2190 C143DS1PK.LC7P2_funext]; ")}
# other tests over the same leaves, chosen by the field `fast` as well: test, import
TEST = {10: ("Smale6AllMasses.C143NonReal.CollarC.FamH.LCE2", "import C143ONRC_H.FamH81E2E3V1\n"), 11: ("Smale6AllMasses.C143NonReal.CollarC.FamH.LCE3", "import C143ONRC_H.FamH81E2E3V1\n"),
        12: ("Smale6AllMasses.C143NonReal.CollarC.FamHk.LCE2k", "import C143ONRC_H.FamHE2kV1\n"), 13: ("Smale6AllMasses.C143NonReal.CollarC.FamHk98.LCE2k", "import C143ONRC_H.FamHE2k98V1\n")}
OPENS = ("open Smale6AllMasses.C143NonReal.FastCheckV2\nopen Smale6AllMasses.C143NonReal.TM2CheckV1\n"
         "open Smale6AllMasses.C143NonReal.CollarC.TreeG\n\n")
LEMMAS = """private theorem checkSheetTreeG_split_of_ok (LC : Int -> Int -> Int -> Int -> TM2LeafCert -> Bool)
    (m2c h2 m3c h3 : Int) (sw se nw ne : SheetTree)
    (hh : (h2 % 2 == 0 && h3 % 2 == 0 && 0 < h2 && 0 < h3) = true)
    (hsw : checkSheetTreeG LC (m2c - h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) sw = true)
    (hse : checkSheetTreeG LC (m2c + h2 / 2) (h2 / 2) (m3c - h3 / 2) (h3 / 2) se = true)
    (hnw : checkSheetTreeG LC (m2c - h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) nw = true)
    (hne : checkSheetTreeG LC (m2c + h2 / 2) (h2 / 2) (m3c + h3 / 2) (h3 / 2) ne = true)
    (he : (checkTreeEdgeCompat sw se false && checkTreeEdgeCompat nw ne false &&
           checkTreeEdgeCompat sw nw true && checkTreeEdgeCompat se ne true) = true) :
    checkSheetTreeG LC m2c h2 m3c h3 (SheetTree.split sw se nw ne) = true := by
  unfold checkSheetTreeG
  simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [Bool.and_eq_true] at he; simp only [Bool.and_eq_true]
  exact And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hsw hse) hnw) hne) he.1.1.1) he.1.1.2) he.1.2) he.2

private theorem allG_cons_ok {a : Type} (f : a -> Bool) (x : a) (xs : List a)
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by simp [hx, hxs]

private theorem allG_append_ok {a : Type} (f : a -> Bool) (xs ys : List a)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [List.all_append, hx, hy]

"""
OPTIONS = "\nset_option Elab.async false\nset_option maxRecDepth 20000\n\n"
CHUNK = 8                         # weight of one list or piece; a leaf weighs 1, 4 or 8: constant, linear or quadratic inverse
WEIGHT = (1, 4, 8)
sys.setrecursionlimit(10000)
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)

class Leaf:
    __slots__ = ("w", "n")
    def __init__(s, w, n=None): s.w, s.n = w, n

def from_pattern(p):
    """a tree without its numbers, out of its pattern: S = split, else one letter a leaf (a + 3 * kill code + class of the inverse; ! before it = the radii of the other pass)"""
    it = iter(p.replace("!", ""))
    def node():
        c = next(it)
        return [node(), node(), node(), node()] if c == "S" else Leaf(WEIGHT[(ord(c) - 97) % 3])
    t = node(); assert next(it, None) is None; return t

def from_record(tok, p=2):
    """a tree out of one line of strip_emit"""
    if tok[p] == "S":
        kids = []; p += 1
        for _ in range(4): n, p = from_record(tok, p); kids.append(n)
        return kids, p
    y = int(tok[p + 3]); q = p + 4 + 78 + 72 * (1, 3, 6)[y]
    return Leaf(WEIGHT[y], pack(tok[p + 1:q])), q

def pack(t):
    """one leaf as one number: bits 0..7 the width W, then slots of W bits: chart, kill code, class, and all integers v as 2 v or -2 v - 1"""
    s = [int(t[0]), int(t[1]), int(t[2])] + [2 * v if v >= 0 else -2 * v - 1 for v in map(int, t[3:])]
    w = max(1, max(x.bit_length() for x in s)); n = w
    for i, x in enumerate(s): n |= x << (8 + w * i)
    return n

leaf = lambda n: isinstance(n, Leaf)
def leaves(n): return 1 if leaf(n) else sum(map(leaves, n))
def weight(n): return n.w if leaf(n) else sum(map(weight, n))
def term(n): return "(C143ONR.LeafPack.pLeaf (nat_lit %d))" % n.n if leaf(n) else "(SheetTree.split %s)" % " ".join(map(term, n))
def quarters(a, b, c, d):
    am, ap, bh = "(%s - %s / 2)" % (a, b), "(%s + %s / 2)" % (a, b), "(%s / 2)" % b
    cm, cp, dh = "(%s - %s / 2)" % (c, d), "(%s + %s / 2)" % (c, d), "(%s / 2)" % d
    return [(am, bh, cm, dh), (ap, bh, cm, dh), (am, bh, cp, dh), (ap, bh, cp, dh)]

class Box:
    def __init__(s, space, name, chart, box, trees, fast, limit):
        whole = limit < 0; limit = abs(limit)                                        # a limit below 0: no tree is cut, whatever its size
        s.joined = fast >= 20; fast %= 20                                            # 20 more: every part file joins its lists into one, `trees`
        s.ns, s.nm, s.box, s.trees, s.limit = space, name, tuple(map(str, box)), trees, limit
        s.lc, s.imp = TEST[fast] if fast in TEST else CHART[chart]; s.fimp, s.pre = FAST.get(fast, ("", "")); s.all = "(checkSheetTreeG %s %s %s %s %s)" % ((s.lc,) + s.box); s.space = "%s.%s" % (space, name)
        s.items = []; cur = []; cw = 0                                             # in the order of the numbers: lists of small trees, larger trees, very large trees
        for i in sorted(trees):
            n, k = leaves(trees[i]), weight(trees[i]); kind = "huge" if n > limit and not whole else ("tree" if k > CHUNK else "")
            if (kind or cw + k > CHUNK) and cur: s.items.append(("list", cur)); cur = []; cw = 0
            if kind: s.items.append((kind, [i]))
            else: cur.append(i); cw += k
        if cur: s.items.append(("list", cur))
        units = []                                                                  # what is not divided between files: (kind, numbers, path, box, node, leaves)
        for k, x in s.items:
            if k == "huge": s.pieces(trees[x[0]], x, "r", s.box, units)
            else: units.append((k, x, "r", s.box, trees[x[0]], sum(leaves(trees[i]) for i in x)))
        s.parts = []; cur = []; cn = 0
        for u in units:
            if cur and cn + u[5] > limit: s.parts.append(cur); cur = []; cn = 0
            cur.append(u); cn += u[5]
        if cur: s.parts.append(cur)
        s.home = {(u[1][0], u[2]): k for k, p in enumerate(s.parts) for u in p}
    def pieces(s, n, i, path, prm, out):
        if leaf(n) or leaves(n) <= s.limit: out.append(("piece", i, path, prm, n, leaves(n))); return
        for q, (k, p) in enumerate(zip(n, quarters(*prm))): s.pieces(k, i, path + str(q), p, out)
    def files(s): return ["P%d" % k for k in range(len(s.parts))] + ["Q%d" % x[0] for k, x in s.items if k == "huge"] + [""]
    def needs(s, f): return sorted({i for u in s.parts[int(f[1:])] for i in u[1]}) if f[:1] == "P" else []     # the trees whose numbers stand in a file
    def join(s, w, nm, prm, kids):
        w("noncomputable def %s : SheetTree := SheetTree.split %s\n" % (nm, " ".join(kids)))
        w("theorem %s_ok : checkSheetTreeG %s %s %s %s %s %s = true :=\n  checkSheetTreeG_split_of_ok %s %s %s %s %s %s (by decide +kernel)\n    %s (by decide +kernel)\n"
          % ((nm, s.lc) + prm + (nm, s.lc) + prm + (" ".join(kids), " ".join(k + "_ok" for k in kids))))
        return nm
    def big(s, w, n, i, path, prm):
        nm = "s%03d_%s" % (i, path)
        if leaf(n) or weight(n) <= CHUNK:
            w("noncomputable def %s : SheetTree := %s\n" % (nm, term(n)))
            w("theorem %s_ok : checkSheetTreeG %s %s %s %s %s %s = true := by %sdecide +kernel\n" % ((nm, s.lc) + prm + (nm, s.pre)))
            return nm
        return s.join(w, nm, prm, [s.big(w, k, i, path + str(q), p) for q, (k, p) in enumerate(zip(n, quarters(*prm)))])
    def top(s, w, n, i, path, prm):
        nm = "s%03d_%s" % (i, path)
        if leaf(n) or leaves(n) <= s.limit: return "%s.P%d.%s" % (s.space, s.home[(i, path)], nm)
        return s.join(w, nm, prm, [s.top(w, k, i, path + str(q), p) for q, (k, p) in enumerate(zip(n, quarters(*prm)))])
    def single(s, w, i, nm):
        w("noncomputable def b%03d : List SheetTree := [%s]\n" % (i, nm))
        w("theorem b%03d_ok : (b%03d).all %s = true :=\n  allG_cons_ok _ _ _ %s_ok rfl\n\n" % (i, i, s.all, nm))
    def text(s, f):
        buf = []; w = buf.append; nm = []
        if f[:1] == "P":
            for k, x, path, prm, n, _ in s.parts[int(f[1:])]:
                if k == "list":
                    last = "c%03d" % x[0]
                    w("noncomputable def %s : List SheetTree := [\n  %s]\n" % (last, ",\n  ".join(term(s.trees[i]) for i in x)))
                    w("theorem %s_ok : (%s).all %s = true := by %sdecide +kernel\n\n" % (last, last, s.all, s.pre))
                elif k == "tree": s.single(w, x[0], s.big(w, s.trees[x[0]], x[0], "r", s.box)); last = "b%03d" % x[0]
                else: last = s.big(w, s.at(x[0], path), x[0], path, prm); w("\n")
                nm.append(last)
            if s.joined: s.joint(w, "trees", nm); last = "trees"
            head = "import C143ONR.LeafPackV1\n" + s.imp + s.fimp
        elif f[:1] == "Q":
            i = int(f[1:]); s.single(w, i, s.top(w, s.trees[i], i, "r", s.box)); last = "b%03d" % i
            head = "".join("import %s.M%sP%d\n" % (s.ns, s.nm, k) for k in sorted({k for (j, _), k in s.home.items() if j == i}))
        else: return s.summary()
        ns = s.space + "." + f
        return head + OPTIONS + "namespace %s\n\n%s%s%s#print axioms %s.%s_ok\n\nend %s\n" % (ns, OPENS, LEMMAS, "".join(buf), ns, last, ns)
    def at(s, i, path):
        n = s.trees[i]
        for q in path[1:]: n = n[int(q)]
        return n
    def joint(s, w, name, nm):
        """one list out of several, and its test"""
        ok = [x + "_ok" for x in nm]
        w("noncomputable def %s : List SheetTree :=\n  %s\n\n" % (name, "".join(x + " ++ (" for x in nm[:-1]) + nm[-1] + ")" * (len(nm) - 1)))
        w("theorem %s_ok : %s.all %s = true := by\n  unfold %s\n  exact %s\n\n" % (name, name, s.all, name, "".join("allG_append_ok _ _ _ %s (" % x for x in ok[:-1]) + ok[-1] + ")" * (len(ok) - 1)))
    def summary(s):
        nm = ["%s.P%d.trees" % (s.space, k) for k in range(len(s.parts))] if s.joined else [s.space + (".Q%d.b%03d" % (x[0], x[0]) if k == "huge" else ".P%d.%s%03d" % (s.home[(x[0], "r")], "c" if k == "list" else "b", x[0])) for k, x in s.items]
        buf = []; s.joint(buf.append, "boxTrees", nm)
        return ("".join("import %s.M%s%s\n" % (s.ns, s.nm, f) for f in s.files()[:-1]) + (OPTIONS.replace("set_option maxRecDepth 20000\n", "") if s.joined else OPTIONS) + "namespace %s\n\n%s%s" % (s.space, OPENS, LEMMAS)
                + "".join(buf)
                + "#print axioms %s.boxTrees_ok\n\nend %s\n" % (s.space, s.space))
