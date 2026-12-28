"""tube_text.py: the Lean texts of all modules of one tube, from its leaves.

A tube covers one box of the parameter plane by leaves.  A leaf is either a FOLD leaf (one certificate for two
solutions that meet inside it) or a PAIR leaf (one certificate for each of the two solutions).  All numbers are whole
numbers in units of 2^-80.  Modules of a tube <T>:
  S<k>   600 tile certificates each            F<k>   the fold certificates
  L      the list of the tile shards           QF     the list of the fold shards
  Q_<g>  the parts of the splitting tree       QD     its upper nodes        QS<k>  one strip of an upper node
  QR<i>  references of the leaves, in blocks   Q      the whole tree         Tube   the final statement
"""
import bisect

TILES = 600          # tile certificates in one shard
CHUNK = 16           # leaves in one evaluation of the tree check
OPEN = ("open HpG354L.PackV1 HpG354L.PackV3 HpG354L.QTreeV1 HpG354L.QMixV1 HpG354L.PackQTV1 HpG354L.PackQTGenV1 "
        "HpG354L.TubeMasterV1 HpureGiant354MasterV1 NCG1HPT.PairFoldKitV1 NCG1HPT.PackPFV1 %s.L %s.QF")
CHECK = "(mbx pfKit) lightMG (msx pfKit) (msy pfKit)"
MAP = "(toMLG pfPacked Lf Ls)"


def shard_text(mod, sym, numbers, fast):
    """S<k>: the certificates as packed whole numbers, one evaluation for each."""
    fl = "true" if sym else "false"
    how = "NCGFAST.TileV1.ok (by decide +kernel)" if fast and numbers else "by decide +kernel"
    out = (["import NCGFAST.TileV1"] if fast and numbers else []) + [
        "import HpG354L.PackV3", "", "set_option Elab.async false", "", "namespace %s" % mod,
        "open HpG354L.PackV1 HpG354L.PackV3", "",
        "noncomputable def D : List Nat := [%s]" % ",\n  ".join("0x%x" % n for n in numbers), ""]
    out += ["theorem c%d : tileOkK %s (nthD D %d) = true := %s" % (k, fl, k, how) for k in range(len(numbers))]
    out.append("theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel" % (len(numbers), fl))
    chain = "".join("all_stepK (D := D) (k := %d) c%d (" % (k, k) for k in range(len(numbers))) + "e" + ")" * len(numbers)
    out += ["set_option maxRecDepth 100000 in", "theorem ok : D.all (tileOk %s) = true :=" % fl, "  " + chain, "", "end %s" % mod, ""]
    return "\n".join(out)


def fold_shard_text(mod, numbers, fast):
    """F<k>: the fold certificates as packed whole numbers."""
    how = "NCGFAST.FoldV1.ok (by decide +kernel)" if fast and numbers else "by decide +kernel"
    out = (["import NCGFAST.FoldV1"] if fast and numbers else []) + [
        "import NCG1HPT.PackPFV1", "", "set_option Elab.async false", "", "namespace %s" % mod,
        "open HpG354L.PackV1 HpG354L.PackV3 NCG1HPT.PackPFV1", "",
        "noncomputable def D : List Nat := [%s]" % ",\n  ".join("0x%x" % n for n in numbers), ""]
    out += ["theorem c%d : pfOkP (nthD D %d) = true := %s" % (k, k, how) for k in range(len(numbers))]
    out.append("theorem e : (D.drop %d).all pfOkP = true := by decide +kernel" % len(numbers))
    chain = "".join("all_stepP (D := D) (k := %d) c%d (" % (k, k) for k in range(len(numbers))) + "e" + ")" * len(numbers)
    out += ["set_option maxRecDepth 100000 in", "theorem ok : D.all pfOkP = true :=", "  " + chain, "", "end %s" % mod, ""]
    return "\n".join(out)


class Tube:
    """leaves: (x0, x1, y0, y1, kind) in rising order, kind F (fold), R (two tiles), S (one tile and its mirror image).
    meta: cid, box, pair, radius, form (1: tree in one module, 2: upper nodes apart), cut (0: always at the middle,
    1: at the free edge nearest to the middle), part (most leaves of a module Q_<g>), folds (certificates of a module F<k>),
    fast_tiles, fast_folds, fast_tree (names of the proof steps), refs (number of modules QR<i>),
    refs_no_limit (one line more in Q: no limit of steps for the theorem refs)."""

    def __init__(self, name, meta, leaves):
        self.ns, self.m, self.leaves = name, meta, leaves
        self.nfold = self.nreg = self.nsym = 0
        self.ref = {}
        for x0, x1, y0, y1, k in leaves:
            if k == "F":
                self.ref[(x0, x1, y0, y1)] = ("F", self.nfold); self.nfold += 1
            elif k == "R":
                self.ref[(x0, x1, y0, y1)] = ("R", self.nreg); self.nreg += 2
            else:
                self.ref[(x0, x1, y0, y1)] = ("S", self.nsym); self.nsym += 1
        self.sreg = -(-self.nreg // TILES); self.ssym = -(-self.nsym // TILES)
        self.nshards = max(1, self.sreg + self.ssym)
        self.nfshards = -(-self.nfold // meta["folds"])
        self.tree = None

    # ---- the splitting tree
    def grow(self):
        if self.tree is not None:
            return
        lv = [l[:4] for l in self.leaves]; ref = self.ref; middle = not self.m["cut"]

        def free(ls, i, j, lo, hi):
            iv = sorted((l[i], l[j]) for l in ls); starts = [s for s, _ in iv]; far = []; m = None
            for _, e in iv:
                m = e if m is None or e > m else m
                far.append(m)
            out = []
            for x in sorted({v for l in ls for v in (l[i], l[j]) if lo < v < hi}):
                k = bisect.bisect_left(starts, x) - 1
                if k >= 0 and far[k] > x:
                    continue
                out.append(x)
            return out

        def build(bx, ls):
            if bx in ref:
                return ("L", bx, 1)
            a, b, c, d = bx
            for ax in ("XY" if b - a >= d - c else "YX"):
                i, j, lo, hi = (0, 1, a, b) if ax == "X" else (2, 3, c, d)
                if middle:
                    m = (lo + hi) // 2
                    assert 2 * m == lo + hi and lo < m < hi
                else:
                    cuts = free(ls, i, j, lo, hi)
                    if not cuts:
                        continue
                    m = min(cuts, key=lambda v: (abs(2 * v - lo - hi), v))
                l1 = [l for l in ls if l[j] <= m]; l2 = [l for l in ls if l[i] >= m]
                assert len(l1) + len(l2) == len(ls) and l1 and l2
                b1, b2 = ((a, m, c, d), (m, b, c, d)) if ax == "X" else ((a, b, c, m), (a, b, m, d))
                p, q = build(b1, l1), build(b2, l2)
                return (ax, bx, p[2] + q[2], m, p, q)
            raise ValueError("no free cut")
        self.tree = build(tuple(self.m["box"]), lv)
        self.parts = []; self.uppers = []; most = self.m["part"]
        self.start = [(0, 0)]          # the names K<n> and U<n> go on from one part to the next

        def count(nd):
            if nd[2] <= CHUNK:
                return 1, 0
            (k1, u1), (k2, u2) = count(nd[4]), count(nd[5])
            return k1 + k2, u1 + u2 + 1

        def part(nd):
            if nd[2] <= most:
                self.parts.append(nd); g = len(self.parts) - 1
                k, u = count(nd); self.start.append((self.start[-1][0] + k, self.start[-1][1] + u))
                return ("P", "%s.Q_%d.R%d" % (self.ns, g, g))
            return (nd[0], nd[1], nd[3], part(nd[4]), part(nd[5]))
        self.top = part(self.tree)

        def collect(nd, name):
            if nd[0] == "P":
                return nd[1], nd[1] + "_ok"
            an, aok = collect(nd[3], None); bn, bok = collect(nd[4], None)
            nm = name or "V%d" % (len(self.uppers) + 1)
            self.uppers.append((nm, nd[0], nd[2], an, aok, bn, bok, nd[1]))
            if self.m["form"] == 1:
                return nm, nm + "_ok"
            return "%s.QD.%s" % (self.ns, nm), "%s.Q.%s_ok" % (self.ns, nm)
        self.root = collect(self.top, "top" if self.m["form"] == 1 else "Vroot")

    # ---- pieces of text
    def box(self, bx):
        return "{ cid := %d, xLo := %d, xHi := %d, yLo := %d, yHi := %d }" % ((self.m["cid"],) + tuple(bx))

    def term(self, nd):
        if nd[0] == "L":
            kind, i = self.ref[nd[1]]
            if kind == "F":
                return "(QT.leaf (PMLeaf.pfold %d %d))" % divmod(i, self.m["folds"])
            if kind == "S":
                s, j = self.sreg + i // TILES, i % TILES
                return "(QT.leaf (PMLeaf.ppair %d %d false %d %d true))" % (s, j, s, j)
            return "(QT.leaf (PMLeaf.ppair %d %d false %d %d false))" % (divmod(i, TILES) + divmod(i + 1, TILES))
        return "(QT.split%s (%d) %s %s)" % (nd[0], nd[3], self.term(nd[4]), self.term(nd[5]))

    def check_end(self, fast):
        return "NCGFAST.SeamV1.ok_check (by decide +kernel)" if fast else "by decide +kernel"

    def strip(self, nm, ax, a, b, fast):
        s, e1, e2 = ("(msx pfKit)", "rEdge", "lEdge") if ax == "X" else ("(msy pfKit)", "tEdge", "bEdge")
        how = "NCGFAST.SeamV1.ok_strip%s (by decide +kernel)" % ax if fast else "by decide +kernel"
        return "theorem %s_strip : stripAll%s (mbx pfKit) %s (qmap %s %s).%s (qmap %s %s).%s = true := %s" % (nm, ax, s, MAP, a, e1, MAP, b, e2, how)

    def node(self, nm, full, ax, bx, aok, bok, strip):
        return "theorem %s_ok : (qmap %s %s).check %s\n    %s = true :=\n  qt_check_split%s (by decide +kernel) %s %s %s" % (nm, MAP, full, CHECK, self.box(bx), ax, aok, bok, strip)

    # ---- modules
    def names(self):
        self.grow()
        out = ["S%d" % k for k in range(self.nshards)] + ["L"] + ["F%d" % k for k in range(self.nfshards)] + ["QF"]
        out += ["Q_%d" % g for g in range(len(self.parts))]
        if self.m["form"] == 2:
            out += ["QD"] + ["QS%d" % k for k in range(len(self.uppers))]
        return out + ["QR%d" % k for k in range(self.m.get("refs", 0))] + ["Q", "Tube"]

    def L(self):
        ns, n = self.ns, self.nshards
        chain = "".join("shardsOk_cons %s.S%d.ok (" % (ns, s) for s in range(n)) + "shardsOk_nil []" + ")" * n
        fl = ["false"] * self.sreg + ["true"] * self.ssym or ["false"]
        return "\n".join(["import HpG354L.PackV3"] + ["import %s.S%d" % (ns, s) for s in range(n)] + [
            "", "namespace %s.L" % ns, "open HpG354L.PackV1 HpG354L.PackV3", "",
            "noncomputable def Ls : List (List Nat) := [%s]" % ", ".join("%s.S%d.D" % (ns, s) for s in range(n)),
            "def fl : List Bool := [%s]" % ", ".join(fl), "set_option maxRecDepth 100000 in",
            "theorem hS : ShardsOk Ls fl := " + chain, "", "end %s.L" % ns, ""])

    def QF(self):
        ns, n = self.ns, self.nfshards
        chain = "".join("fshardsOkG_cons pfPacked %s.F%d.ok (" % (ns, k) for k in range(n)) + "fshardsOkG_nil pfPacked" + ")" * n
        return "\n".join(["import HpG354L.PackQTGenV1", "import NCG1HPT.PackPFV1", "import %s.L" % ns] + ["import %s.F%d" % (ns, k) for k in range(n)] + [
            "", "set_option Elab.async false", "", "namespace %s.QF" % ns,
            "open HpG354L.PackV1 HpG354L.PackV3 HpG354L.PackQTGenV1 NCG1HPT.PackPFV1", "",
            "noncomputable def Lf : List (List Nat) := [%s]" % ", ".join("%s.F%d.D" % (ns, k) for k in range(n)),
            "set_option maxRecDepth 100000 in", "theorem hF : FShardsOkG pfPacked Lf := " + chain, "", "end %s.QF" % ns, ""])

    def head(self, imports, mod):
        return ["import %s" % i for i in imports] + ["", "set_option Elab.async false", "", "namespace %s" % mod, OPEN % (self.ns, self.ns), ""]

    def Q_part(self, g):
        self.grow()
        fast = self.m["fast_tree"]; mod = "%s.Q_%d" % (self.ns, g); cnt = list(self.start[g])
        out = self.head((["NCGFAST.SeamV1"] if fast else []) + ["%s.QF" % self.ns], mod)

        def em(nd, name):
            if nd[2] <= CHUNK:
                cnt[0] += 1; nm = name or "K%d" % cnt[0]
                out.append("noncomputable def %s : QT PMLeaf := %s" % (nm, self.term(nd)))
                out.append("theorem %s_ok : (qmap %s %s).check %s\n    %s = true := %s" % (nm, MAP, nm, CHECK, self.box(nd[1]), self.check_end(fast)))
                return nm
            a = em(nd[4], None); b = em(nd[5], None); cnt[1] += 1; nm = name or "U%d" % cnt[1]
            out.append("noncomputable def %s : QT PMLeaf := QT.split%s (%d) %s %s" % (nm, nd[0], nd[3], a, b))
            out.append(self.strip(nm, nd[0], a, b, fast))
            out.append(self.node(nm, nm, nd[0], nd[1], a + "_ok", b + "_ok", nm + "_strip"))
            return nm
        em(self.parts[g], "R%d" % g)
        return "\n".join(out + ["", "end %s" % mod, ""])

    def QD(self):
        self.grow()
        out = self.head(["%s.QF" % self.ns] + ["%s.Q_%d" % (self.ns, g) for g in range(len(self.parts))], self.ns + ".QD")
        for nm, ax, mid, an, _, bn, _, _ in self.uppers:
            out.append("noncomputable def %s : QT PMLeaf := QT.split%s (%d) %s %s" % (nm, ax, mid, an, bn))
        return "\n".join(out + ["noncomputable def top : QT PMLeaf := %s" % self.root[0], "", "end %s.QD" % self.ns, ""])

    def QS(self, k):
        self.grow()
        fast = self.m["fast_tree"]; nm, ax, _, an, _, bn, _, _ = self.uppers[k]; mod = "%s.QS%d" % (self.ns, k)
        out = self.head((["NCGFAST.SeamV1"] if fast else []) + ["%s.QD" % self.ns], mod)
        return "\n".join(out + [self.strip(nm, ax, an, bn, fast), "", "end %s" % mod, ""])

    def blocks(self):
        """the parts of the tree in rising order, dealt out to the modules QR<i>"""
        b = ["%s.Q_%d.R%d" % (self.ns, g, g) for g in range(len(self.parts))]; n = self.m["refs"]
        return [b[i::n] for i in range(n)]

    def QR(self, i):
        self.grow()
        p = self.blocks()[i]; ns = self.ns
        lines = ["theorem r_%s : %s.leaves.all (refOkP Lf Ls fl) = true := by decide +kernel" % (b.rsplit(".", 1)[1], b) for b in p]
        return "%s\nimport %s.QF\n\nset_option Elab.async false\n\n%s\nnamespace %s.QR%d\n%s\n\n%s\n\nend %s.QR%d\n" % (
            "\n".join("import " + b.rsplit(".", 1)[0] for b in p), ns, self.m["refs_head"], ns, i, OPEN % (ns, ns), "\n".join(lines), ns, i)

    def Q(self):
        self.grow()
        ns = self.ns; CB = self.box(self.m["box"]); up = self.uppers; nr = self.m.get("refs", 0)
        if self.m["form"] == 1:
            out = self.head(["%s.QF" % ns] + ["%s.Q_%d" % (ns, g) for g in range(len(self.parts))], ns + ".Q")
            for nm, ax, mid, an, aok, bn, bok, bx in up:
                out.append("noncomputable def %s : QT PMLeaf := QT.split%s (%d) %s %s" % (nm, ax, mid, an, bn))
                out.append(self.strip(nm, ax, an, bn, False))
                out.append(self.node(nm, nm, ax, bx, aok, bok, nm + "_strip"))
            if not up:
                out.append("noncomputable def top : QT PMLeaf := %s" % self.root[0])
                out.append("theorem top_ok : (qmap %s top).check %s\n    %s = true := %s" % (MAP, CHECK, CB, self.root[1]))
        else:
            out = self.head(["%s.QR%d" % (ns, j) for j in range(nr)] + ["%s.QD" % ns] + ["%s.QS%d" % (ns, k) for k in range(len(up))], ns + ".Q")
            for k, (nm, ax, mid, an, aok, bn, bok, bx) in enumerate(up):
                out.append(self.node(nm, "%s.QD.%s" % (ns, nm), ax, bx, aok, bok, "%s.QS%d.%s_strip" % (ns, k, nm)))
            out.append("noncomputable def top : QT PMLeaf := %s.QD.top" % ns)
            out.append("theorem top_ok : (qmap %s top).check %s\n    %s = true := %s" % (MAP, CHECK, CB, self.root[1]))
        refs = "theorem refs : top.leaves.all (refOkP Lf Ls fl) = true := by decide +kernel"
        if self.m.get("refs_no_limit"):                      # one very large tube
            refs = "set_option maxHeartbeats 0 in\n" + refs
        if nr:
            T = [("theorem all_s%s {f : PMLeaf -> Bool} {m : Int} {%s %s : QT PMLeaf} (h1 : %s.leaves.all f = true) (h2 : %s.leaves.all f = true) : "
                  "(QT.split%s m %s %s).leaves.all f = true := by\n  show (%s.leaves ++ %s.leaves).all f = true\n  rw [List.all_append, h1, h2]; rfl") % (
                      ax, a, b, a, b, ax, a, b, a, b) for ax, a, b in (("X", "l", "r"), ("Y", "d", "u"))]
            nm = {b: "%s.QR%d.r_%s" % (ns, i, b.rsplit(".", 1)[1]) for i, p in enumerate(self.blocks()) for b in p}
            for n, ax, _, an, _, bn, _, _ in up:
                T.append("theorem r_%s : %s.QD.%s.leaves.all (refOkP Lf Ls fl) = true := all_s%s %s %s" % (n, ns, n, ax, nm[an], nm[bn]))
                nm["%s.QD.%s" % (ns, n)] = "r_" + n
            refs = "\n".join(T) + "\ntheorem refs : top.leaves.all (refOkP Lf Ls fl) = true := " + nm[self.root[0]]
        return "\n".join(out + ["", refs, "theorem valid : ValidTubeIS %s ((qmap %s top).tube (mtu pfKit) %s) :=" % (CB, MAP, CB),
                                "  packed_qmix_validG pfPacked hF hS refs top_ok", "", "end %s.Q" % ns, ""])

    def Tube(self):
        ns, m = self.ns, self.m; CB = self.box(m["box"])
        return "\n".join([
            "import %s.Q" % ns, "", "namespace %s.Tube" % ns,
            "open HpG354L.PackV1 HpG354L.QTreeV1 HpG354L.QMixV1 " + ("" if m["short_open"] else "HpG354L.PackQTV1 ") + "HpG354L.PackQTGenV1 HpG354L.TubeMasterV1 HpureGiant354MasterV1 "
            "NCG1HPT.PairFoldKitV1 NCG1HPT.PackPFV1", "",
            m["head"] % (m["cid"], m["pair"], self.nfold, m["radius"], len(self.leaves) - self.nfold),
            "noncomputable def U := (qmap (toMLG pfPacked %s.QF.Lf %s.L.Ls) %s.Q.top).tube (mtu pfKit) %s" % (ns, ns, ns, CB), "",
            "theorem tube_ok : ValidTubeIS %s U := %s.Q.valid" % (CB, ns), "", "end %s.Tube" % ns, "", "#print axioms %s.Tube.tube_ok" % ns, ""])
