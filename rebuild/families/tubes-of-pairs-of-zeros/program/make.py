#!/usr/bin/env python3
"""make.py MODULE OUT [DATA]     writes the Lean text of one module of a pair tube to OUT/<path>.lean
make.py --tube NAME OUT [DATA]  writes all modules of one tube, for instance  --tube HpH2TC.C9907r170g00

A tube is a tree over a box: every knot halves its box in x2 or in x3, every leaf is certified by itself, and along every
cut the leaves of both sides have to fit together. The modules of a tube NAME are
  NAME.D000, D001, ..  the leaves, each packed into one whole number, and for each the proof by evaluation that its test holds
  NAME.L               the list of all leaves, with the proof that all tests hold
  NAME.K000, ..        the small parts of the tree (up to 16 leaves), with the proof that they fit along their cuts
  NAME.S000, ..        for large tubes: the next knots of the tree, each with the proof for its cut
  NAME.Tree            the top of the tree and the certificate for the whole box
  NAME.Tube            the theorem that the box is covered by a tube with exactly one zero in it, beside the explicit one
The table DATA/<NAME>.zip keeps the box, the shape of the tree and, leaf by leaf, one zero, two radii and seven scales.
A zero is kept as the text gives it, cut at 2^-80. Where one of its parts is smaller than about 10^-8 that cut takes away last
digits which a few numbers of the inverse need; for such leaves the table names these numbers and what has to be added to them.
For a CROSS leaf (kind 2) the table also keeps 28 numbers of two vectors that were found by a least squares fit.
Python alone is enough, and every machine gives the same text; from Python 3.13 on it is fast."""
import array
import json
import os
import sys
import zipfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leaf import leaf, SC

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "tubes")
TYPE = {"f8": "d", "i8": "q", "u4": "I", "u2": "H", "u1": "B"}


def arrays(path):
    """the arrays of a table: an archive with one text file for each, <name>.<type>.<numbers a line>.txt, every line one row in hexadecimal digits (type `text`: decimal numbers)"""
    A = {}
    with zipfile.ZipFile(path) as z:
        for f in z.namelist():
            name, kind, width = f[:-4].split(".")
            t = z.read(f).decode()
            if kind == "text":
                A[name] = t.split()
                continue
            a = array.array(TYPE[kind], bytes.fromhex(t))
            assert a.itemsize == int(kind[1])
            if sys.byteorder == "big":
                a.byteswap()
            A[name] = a
    return A


def table(name, data):
    """head and arrays of a tube"""
    p = os.path.join(data, name)
    return json.load(open(p + ".json")), arrays(p + ".zip")


class Tube:
    def __init__(self, name, head, arr):
        self.name, self.h, self.a = name, head, arr
        self.eps, self.r = head["eps"], head["radius"]
        self.ea = " ".join("1" if e == 1 else "(-1)" for e in self.eps)
        self.box = [int(v) for v in head["box"]]
        self.lps, self.kpm, self.chunk, self.budget = head["leaves_a_file"], head["parts_a_file"], head["leaves_a_part"], head["tiles_a_file"]
        self.n = len(arr["kind"])
        self.x = 2 in arr["kind"]
        self.X = "X" if self.x else ""
        self.LS = "%s.L.Ls" % name
        self.add, at = {}, 0                          # leaf -> numbers to correct: (place in the list, what is added)
        for j, n in zip(arr["add_leaf"].tolist(), arr["add_count"].tolist()):
            self.add[j] = list(zip(arr["add_place"][at:at + n].tolist(), arr["add_value"][at:at + n].tolist()))
            at += n
        cross = [int(v) for v in arr.get("cross", ())]
        self.cross = {j: cross[28 * i:28 * i + 28] for i, j in enumerate(j for j in range(self.n) if arr["kind"][j] == 2)}
        self.nsh = (self.n + self.lps - 1) // self.lps
        self.tree()

    # ---- the tree: shape 0 leaf, 1 halved in x2, 2 halved in x3, in the order knot, first half, second half
    def tree(self):
        shape = self.a["shape"].tolist()
        below, stack = [1] * len(shape), []           # leaves below every knot
        for i in range(len(shape) - 1, -1, -1):
            if shape[i]:
                below[i] = stack.pop() + stack.pop()
            stack.append(below[i])
        assert stack == [self.n], "shape and leaves do not fit"
        self.leaf_box, self.parts, self.inner, tiles = [], [], [], []
        pos = 0

        def halves(c, box):
            a, b, d, e = box
            m = (a + b) // 2 if c == 1 else (d + e) // 2
            return m, ((a, m, d, e), (m, b, d, e)) if c == 1 else ((a, b, d, m), (a, b, m, e))

        def small(box):
            """a part with few leaves as one term"""
            nonlocal pos
            c = shape[pos]
            pos += 1
            if c == 0:
                j = len(self.leaf_box)
                self.leaf_box.append(box)
                return "(PTree.leaf %d %d)" % (j // self.lps, j % self.lps), (1, 1, 1, 1)
            m, (one, two) = halves(c, box)
            t1, s1 = small(one)
            t2, s2 = small(two)
            return "(PTree.%s (%d) %s %s)" % ("splitX" if c == 1 else "splitY", m, t1, t2), sides(c, s1, s2)

        def sides(c, s, t):
            """leaves along the left, right, lower and upper side"""
            return (s[0], t[1], s[2] + t[2], s[3] + t[3]) if c == 1 else (s[0] + t[0], s[1] + t[1], s[2], t[3])

        def walk(box):
            nonlocal pos
            if below[pos] <= self.chunk:
                t, s = small(box)
                self.parts.append((t, box))
                return ("c", len(self.parts) - 1), s
            c = shape[pos]
            pos += 1
            m, (one, two) = halves(c, box)
            r1, s1 = walk(one)
            r2, s2 = walk(two)
            self.inner.append(("splitX" if c == 1 else "splitY", m, box, r1, r2))
            tiles.append(s1[1] + s2[0] if c == 1 else s1[3] + s2[2])
            return ("n", len(self.inner) - 1), sides(c, s1, s2)
        self.top, _ = walk(tuple(self.box))
        self.nk = (len(self.parts) + self.kpm - 1) // self.kpm
        self.split(tiles)

    def split(self, tiles):
        """which knots go into which S file: whole branches with up to `budget` tiles along their cuts, level by level"""
        kids = [[r[1] for r in (e[3], e[4]) if r[0] == "n"] for e in self.inner]
        self.kids, self.home, self.sfiles, rest = kids, {}, [], set(range(len(self.inner)))
        if self.top[0] == "n" and sum(tiles) > self.budget:
            root = self.top[1]
            while root in rest:
                load = {}
                for i in range(len(self.inner)):
                    if i in rest:
                        load[i] = tiles[i] + sum(load[c] for c in kids[i] if c in rest)
                if load[root] <= self.budget:
                    break
                blocks, stack = [], [root]
                while stack:
                    x = stack.pop()
                    ch = [c for c in kids[x] if c in rest]
                    if load[x] <= self.budget or not ch:
                        st, s2 = [], [x]
                        while s2:
                            y = s2.pop()
                            st.append(y)
                            s2.extend(c for c in kids[y] if c in rest)
                        blocks.append((load[x], sorted(st)))
                    else:
                        stack.extend(reversed(ch))
                cur = None
                for t, st in blocks:
                    if cur is None or cur[1] + t > self.budget:
                        cur = [0, 0, []]
                        self.sfiles.append(cur)
                    cur[1] += t
                    cur[2].extend(st)
                for j, f in enumerate(self.sfiles):
                    for i in f[2]:
                        if i in rest:
                            self.home[i] = j
                            rest.discard(i)
            for j, f in enumerate(self.sfiles):
                f[2].sort()
                level = 0
                for i in f[2]:
                    for c in kids[i]:
                        if self.home[c] != j:
                            level = max(level, self.sfiles[self.home[c]][0])
                f[0] = level + 1
        self.rest = sorted(rest)

    def ref(self, r):
        return "%s.K%03d.c%d" % (self.name, r[1] // self.kpm, r[1]) if r[0] == "c" else "n%d" % r[1]

    def imports(self, knots, here):
        ks, ss = set(), set()
        for i in knots:
            for kind, j in self.inner[i][3:5]:
                if kind == "c":
                    ks.add(j // self.kpm)
                elif self.home.get(j, here) != here:
                    ss.add(self.home[j])
        return ks, ss

    def knot(self, i):
        word, m, bx, ra, rb = self.inner[i]
        a, b, LS = self.ref(ra), self.ref(rb), self.LS
        strip = "strip%sK %s %s %s %d %d" % ((word[-1], LS, a, b) + ((bx[2], bx[3]) if word == "splitX" else (bx[0], bx[1])))
        return ["noncomputable def n%d : PTree := PTree.%s (%d) %s %s\n" % (i, word, m, a, b),
                ("theorem n%d_ok : ptreeOk %s [] false %d %d %d %d n%d = true := by\n"
                 "  show ptreeOk %s [] false %d %d %d %d (PTree.%s (%d) %s %s) = true\n"
                 "  exact ptreeOk_%s (by decide) %s_ok %s_ok (show %s = true by decide +kernel)\n"
                 % ((i, LS) + bx + (i, LS) + bx + (word, m, a, b, word, a, b, strip)))]

    # ---- the texts
    def D(self, s):
        A, X, hx, sky = self.a, self.X, [], self.h["processor"] == "avx512"
        for j in range(s * self.lps, min(self.n, (s + 1) * self.lps)):
            z, r = A["zero"][14 * j:14 * j + 14], A["radii"][8 * j:8 * j + 8]
            rcert, rtube = (sum(r[c + k] << 32 * k for k in range(4)) for c in (0, 4))
            f = leaf([(z[i], z[i + 1]) for i in range(0, 14, 2)], self.eps, self.leaf_box[j], A["kind"][j], rcert, rtube,
                     [int(v * SC) for v in A["scales"][7 * j:7 * j + 7]], sky, self.cross.get(j, ()))
            for i, v in self.add.get(j, ()):
                f[i] += v
            z = [2 * v if v >= 0 else -2 * v - 1 for v in f]
            w = max(1, max(v.bit_length() for v in z))
            N = w
            for i, v in enumerate(z):
                N |= v << (8 + w * i)
            hx.append("0x%x" % N)
        m, name = len(hx), "%s.D%03d" % (self.name, s)
        out = ["import HpG354T.PairPackV2"] + (["import FJCROSS.PairPackXV1"] if self.x else []) + ["", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
               "namespace %s" % name, "open HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2" + (" FJCROSS.PairPackXV1" if self.x else ""), "",
               "noncomputable def D : List Nat := [%s]\n" % ", ".join(hx)]
        out += ["theorem c%d : leafOkK%s %s %d (nthD D %d) = true := by decide +kernel" % (k, X, self.ea, self.r, k) for k in range(m)]
        pr = "all_drop_ge D %d (leafOk%s %s %d) (by decide)" % (m, X, self.ea, self.r)
        for k in range(m - 1, -1, -1):
            pr = "all_stepL%s c%d (%s)" % (X, k, pr)
        return out + ["", "theorem ok : D.all (leafOk%s %s %d) = true := all_of_drop_zero%s (%s)\n" % (X, self.ea, self.r, X, pr), "end %s" % name]

    def L(self):
        X, name = self.X, self.name
        hs = "pshardsOk%s_nil %s %d" % (X, self.ea, self.r)
        for s in range(self.nsh - 1, -1, -1):
            hs = "pshardsOk%s_cons %s.D%03d.ok (%s)" % (X, name, s, hs)
        out = ["import HpG354T.PairPackV1"] + (["import FJCROSS.PairPackXV1"] if self.x else []) + ["import %s.D%03d" % (name, s) for s in range(self.nsh)]
        return out + ["", "set_option maxRecDepth 100000", "", "namespace %s.L" % name, "open HpG354L.PackV1 HpG354T.PairPackV1" + (" FJCROSS.PairPackXV1" if self.x else ""), "",
                      "noncomputable def Ls : List (List Nat) := [%s]\n" % ", ".join("%s.D%03d.D" % (name, s) for s in range(self.nsh)),
                      "theorem hS : PShardsOk%s %s %d Ls := %s\n" % (X, self.ea, self.r, hs), "end %s.L" % name]

    def K(self, k):
        name = "%s.K%03d" % (self.name, k)
        out = ["import %s.L" % self.name, "import HpG354T.PairPackV2", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
               "namespace %s" % name, "open HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1", ""]
        for c in range(k * self.kpm, min(len(self.parts), (k + 1) * self.kpm)):
            e, bx = self.parts[c]
            out += ["noncomputable def c%d : PTree := %s\n" % (c, e),
                    "theorem c%d_ok : ptreeOk %s [] false %d %d %d %d c%d = true := ptreeOk_of_K (by decide +kernel)\n" % ((c, self.LS) + bx + (c,))]
        return out + ["end %s" % name]

    def S(self, j):
        level, tiles, knots = self.sfiles[j]
        ks, ss = self.imports(knots, j)
        n = self.name
        out = ["import %s.L" % n] + ["import %s.K%03d" % (n, k) for k in sorted(ks)] + ["import %s.S%03d" % (n, q) for q in sorted(ss)]
        out += ["import HpG354T.PairPackV2", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "", "namespace %s.Tree" % n,
                "open HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2", "",
                "/-- ncgen1 Tree split part %d (level %d, %d seam tiles, %d nodes) of %s.Tree -/" % (j, level, tiles, len(knots), n)]
        for i in knots:
            out += self.knot(i)
        return out + ["end %s.Tree" % n]

    def Tree(self):
        n, LS, h = self.name, self.LS, self.h
        if self.sfiles:
            ks, ss = self.imports(self.rest, -1)
            if self.top[0] == "n" and self.top[1] in self.home:
                ss.add(self.home[self.top[1]])
            out = ["import %s.L" % n] + ["import %s.K%03d" % (n, k) for k in sorted(ks)] + ["import %s.S%03d" % (n, q) for q in sorted(ss)]
        else:
            out = ["import %s.L" % n] + ["import %s.K%03d" % (n, k) for k in range(self.nk)]
        out += ["import HpG354T.PairPackBridgeV2"] + (["import FJCROSS.PairPackXV1"] if self.x else [])
        out += ["", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "", "namespace %s.Tree" % n,
                "open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairCheckV1 "
                "HpG354T.PairPackV1 HpG354T.PairPackV2 HpG354T.PairPackBridgeV2", "",
                "/-- pair certificate: cell %s, genuine root %s, collinear signs %s, r = %d, box [%d, %d] x [%d, %d] / 2^80 -/"
                % ((h["cell"], h["zero"], "".join("+" if e == 1 else "-" for e in self.eps), self.r) + tuple(self.box))]
        for i in self.rest:
            out += self.knot(i)
        rt = self.ref(self.top)
        args = (self.ea, self.r, LS, LS) + tuple(self.box) + (n, rt)
        if self.x:
            cert = ("theorem cert_ok : FJCROSS.PairCrossCheckV1.checkPairCertX %s %d (tree.toST %s) (FJCROSS.PairPackXV1.precsX %s tree) %d %d %d %d = true :=\n"
                    "  FJCROSS.PairPackXV1.pairCertX_of_ptree %s.L.hS (by decide) (by decide) %s_ok\n" % args)
        else:
            cert = ("theorem cert_ok : checkPairCert %s %d (tree.toST %s) (precs %s tree) %d %d %d %d = true :=\n"
                    "  pairCert_of_ptree %s.L.hS (by decide) (by decide) %s_ok\n" % args)
        return out + ["noncomputable def tree : PTree := %s\n" % rt, cert, "end %s.Tree" % n, "", "#print axioms %s.Tree.cert_ok" % n]

    def Tube(self):
        n, h, box = self.name, self.h, "%d %d %d %d" % tuple(self.box)
        lemma = "FJCROSS.PairCrossSoundV1.pairCertX_validTubeIS4" if self.x else "HpG354T.PairTransitV1.pairCert_validTubeIS4"
        return ["import %s.Tree" % n, "import FJCROSS.PairCrossSoundV1" if self.x else "import HpG354T.PairTransitV1", "", "namespace %s.Tube" % n, "",
                "/-- Giant354 cell %s: collinear crossing pair tube (genuine root %s, collinear root %s, signs %s), box / 2^80 = [%d, %d] x [%d, %d]. -/"
                % ((h["cell"], h["zero"], h["explicit"], "".join("+" if e == 1 else "-" for e in self.eps)) + tuple(self.box)),
                "theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 %s (HpG354T.PairSoundV1.pairTube %s %d (%s.Tree.tree.toST %s.L.Ls) %s) :=" % (box, self.ea, self.r, n, n, box),
                "  %s %s.Tree.cert_ok" % (lemma, n), "", "end %s.Tube" % n, "", "#print axioms %s.Tube.tube_ok" % n]

    def modules(self):
        return ["D%03d" % s for s in range(self.nsh)] + ["L"] + ["K%03d" % k for k in range(self.nk)] + ["S%03d" % j for j in range(len(self.sfiles))] + ["Tree", "Tube"]

    def text(self, part):
        return "\n".join(getattr(self, part)() if part in ("L", "Tree", "Tube") else getattr(self, part[0])(int(part[1:]))) + "\n"


def write(tube, part, out):
    p = os.path.join(out, *tube.name.split("."), part + ".lean")
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(tube.text(part))


def main():
    a = sys.argv[1:]
    whole = a[0] == "--tube"
    name, part = (a.pop(1), None) if whole else a[0].rsplit(".", 1)
    out, data = a[1], a[2] if len(a) > 2 else DATA
    t = Tube(name, *table(name, data))
    if not whole and part not in t.modules():
        sys.exit("%s has no module %s" % (name, part))
    for p in (t.modules() if whole else [part]):
        write(t, p, out)


if __name__ == "__main__":
    main()
