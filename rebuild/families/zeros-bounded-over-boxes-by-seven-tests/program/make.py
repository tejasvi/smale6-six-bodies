#!/usr/bin/env python3
"""make.py MODULE OUT [DATA]        writes the Lean text of one module to OUT/<module>.lean
make.py --group PREFIX OUT [DATA]  writes all modules of one group: P for P_000, P_001 .., or for PS_000 .., PW_000 .. (then with every box)

Each box of parameters is proved by seven tests (cones.py). DATA/boxes.tsv has two kinds of lines:
  B  module, number that its head names, then its boxes, each as: name x2low x2high x3low x3high
  W  prefix P, number k, name and the four sides of the box, how it is cut, number of the first file S that belongs to it, how many of them
A box of kind W is halved first. The cut is written from the outside to the inside: x or y for a cut in x2 or x3, then the two halves; a point for
a piece that stays whole. The trees of its pieces go into the files PS_<n> of about 400,000 bytes, the file PW_<k> puts them together."""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cones as C

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")
KINDS = {c[0]: c for c in C.CONES}
ORDER = ["t8a", "t8b", "dp7", "e5", "e1", "e2", "e3"]
BYTES = 400000
HEAD = ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option Elab.async false", "", "noncomputable section", ""]
OPEN = "open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf"
SIDE = "(by simp only [%s, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num)"


def sides(a, b, c, d):
    """x2 and x3 - x2 over the box, times 2^80"""
    return [C.frac_to_i80(v) for v in (a, b, c - b, d - a)]


def qbox(a, b, c, d):
    return "(H2CellHRMix.QBox (%s : ℚ) (%s : ℚ) (%s : ℚ) (%s : ℚ))" % (a, b, c, d)


def piece(K, box, says, out, place):
    """the seven trees over a box and the theorem hR_K, as lines behind `out`. The subtrees go as blocks of lines to place(block, name), which puts
    them somewhere and says how the name is written here"""
    s = sides(*box)
    fields = []
    for cone in ORDER:
        _, fn, ty, check, cap = KINDS[cone]
        tree, _ = C.solve_par_tree(cone, fn, *s, max_depth=60, budget=10 ** 6)
        if tree is None:
            raise ValueError("test %s fails on %s" % (cone, K))
        subs, names = [], []
        whole = C.split_subtrees(tree, *s, cap, subs)
        for i, (sub, x0, x1, t0, t1, _) in enumerate(subs):
            q = "%s_%s_%d" % (K, cone, i)
            block = []
            term = C.emit_flat_tree(block, "s_" + q, cone, ty, sub, [0])
            block = [l.replace("def ", "noncomputable def ", 1) if l.startswith("def ") else l for l in block]
            block.append("noncomputable def tr_%s : HRParTree %s := %s" % (q, ty, term))
            block.append("theorem tr_%s_ok : tr_%s.checkCover %s (%d) (%d) (%d) (%d) = true := by decide +kernel" % (q, q, check, x0, x1, t0, t1))
            names.append(place(block, "tr_" + q))

        def join(k):
            if k["type"] == "sub":
                return names[k["sid"]], names[k["sid"]] + "_ok"
            if k["type"] == "splitX":
                (d1, p1), (d2, p2) = join(k["left"]), join(k["right"])
                return "(HRParTree.splitX (%d) %s %s)" % (k["xMid"], d1, d2), "(hrParCover_splitX (by decide) (by decide) %s %s)" % (p1, p2)
            (d1, p1), (d2, p2) = join(k["bot"]), join(k["top"])
            return "(HRParTree.splitT (%d) %s %s)" % (k["tMid"], d1, d2), "(hrParCover_splitT (by decide) (by decide) %s %s)" % (p1, p2)

        term, proof = join(whole)
        out += ["noncomputable def %s_%s_tree : HRParTree %s := %s" % (K, cone, ty, term),
                "theorem %s_%s_ok : %s_%s_tree.checkCover %s (%d) (%d) (%d) (%d) = true :=" % ((K, cone, K, cone, check) + tuple(s)), "  " + proof]
        fields.append("%s := %s_%s_tree" % (cone, K, cone))
    side = SIDE % ("cert_" + K)
    out += ["noncomputable def cert_%s : ParBand7Cert :=" % K,
            "  { xLo := %d, xHi := %d, tLo := %d, tHi := %d, %s }" % (*s, ", ".join(fields)),
            "theorem cert_%s_ok : checkPB7 cert_%s = true :=" % (K, K),
            "  pb7_of_parts cert_%s (by decide) %s" % (K, " ".join("%s_%s_ok" % (K, c) for c in ORDER)),
            "/-- slot-free hR on %s (all seven cones pass) -/" % says,
            "theorem hR_%s (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut %s U :=" % (K, qbox(*box)),
            "  hrOut_box_pure cert_%s cert_%s_ok (by norm_num) %s %s %s %s U" % (K, K, side, side, side, side), ""]


def key(name):
    return "".join(ch for ch in name if ch.isalnum())


def batch(module, number, boxes):
    """several boxes in one file, each with its trees"""
    L = ["import H2WallLeafV14", ""] + HEAD + ["namespace %s" % module, "",
         "/-! %s (hpH2, gen_pureboxes_v1): slot-free hR on %s boxes where all seven escape cones pass (H2WallLeaf.hrOut_box_pure). -/" % (module, number), "", OPEN, ""]

    def place(block, q):
        L.extend(block)
        return q
    for name, *box in boxes:
        piece(key(name), box, "box " + name, L, place)
    return "\n".join(L + ["end %s" % module, "", "end", ""] + ["#print axioms %s.hR_%s" % (module, key(b[0])) for b in boxes] + [""]) + "\n"


def cut(shape, box, path=""):
    """the pieces of a box: (tree, rest of the shape); a tree is a path or (letter, middle, half, half)"""
    a, b, c, d = box
    s, shape = shape[0], shape[1:]
    if s == ".":
        return (path, box), shape
    m = (a + b) / 2 if s == "x" else (c + d) / 2
    one, two = ((a, m, c, d), (m, b, c, d)) if s == "x" else ((a, b, c, m), (a, b, m, d))
    t1, shape = cut(shape, one, path + "0")
    t2, shape = cut(shape, two, path + "1")
    return (s, m, t1, t2), shape


def split(prefix, k, name, box, shape, first):
    """a box in pieces: yields the files S from number `first` on and then the file W"""
    K = key(name)
    tree, rest = cut(shape, box)
    assert rest == ""
    pieces, files, used, now, size = [], [], [], [], 0

    def walk(t):
        if len(t) == 2:
            pieces.append(t)
        else:
            walk(t[2])
            walk(t[3])
    walk(tree)

    def flush():
        nonlocal now, size
        n = "%sS_%03d" % (prefix, first + len(files))
        L = ["import H2WallLeafV14", ""] + HEAD + ["namespace %s" % n, "",
             "/-! %s (race64c for hpH2, gen_pureboxes_split_v3): %d cone-tree subtree blocks (gen_pureboxes_v1 text) for split pure boxes. -/" % (n, len(now)), "", OPEN, ""]
        files.append((n, "\n".join(L + [l for b in now for l in b] + ["end %s" % n, "", "end", ""]) + "\n"))
        now, size = [], 0

    def place(block, q):
        nonlocal size
        b = sum(len(l) + 1 for l in block)
        if now and size + b > BYTES:
            flush()
        now.append(block)
        size += b
        n = "%sS_%03d" % (prefix, first + len(files))
        if n not in used:
            used.append(n)
        return "%s.%s" % (n, q)
    lines = []
    for path, part in pieces:
        P = "%ss%s" % (K, path)
        piece(P, part, "piece " + P, lines, place)
    if now:
        flush()
    yield from files
    n = "%sW_%03d" % (prefix, k)

    def join(t):
        if len(t) == 2:
            return "(hR_%ss%s U)" % (K, t[0])
        return "(H2CellHRMix.hrOut_split_%s (%s : ℚ) %s %s)" % (t[0], t[1], join(t[2]), join(t[3]))
    L = ["import %s" % m for m in sorted(used)] + [""] + HEAD + ["namespace %s" % n, "",
         "/-! %s (race64c for hpH2, gen_pureboxes_split_v3): slot-free hR on box %s from %d pieces where all seven escape cones pass "
         "(H2WallLeaf.hrOut_box_pure + H2CellHRMix.hrOut_split_x / _y). -/" % (n, name, len(pieces)), "", OPEN, ""] + lines + [
         "/-- slot-free hR on box %s (%d pieces, all seven cones pass on each) -/" % (name, len(pieces)),
         "theorem hR_%s (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut %s U :=" % (K, qbox(*box)),
         "  %s" % join(tree)[1:-1], "", "end %s" % n, "", "end", "", "#print axioms %s.hR_%s" % (n, K), ""]
    yield n, "\n".join(L) + "\n"


def rows(data=DATA):
    """module or (prefix, k) -> what is needed for it"""
    with open(os.path.join(data, "boxes.tsv"), encoding="utf-8") as f:
        for l in f:
            a = l.rstrip("\n").split("\t")
            box = lambda w: tuple(Fr(v) for v in w)
            if a[0] == "B":
                yield a[1], "B", (a[1], a[2], [(b.split(" ")[0], *box(b.split(" ")[1:])) for b in a[3:]])
            elif a[0] == "W":
                yield a[1], "W", (a[1], int(a[2]), a[3], box(a[4:8]), a[8], int(a[9])), int(a[10])


def make(r):
    if r[1] == "B":
        yield r[0], batch(*r[2])
    else:
        yield from split(*r[2])


def main():
    a = sys.argv[1:]
    whole = a[0] == "--group"
    want, out = (a[1], a[2]) if whole else (a[0], a[1])
    data = (a[3:] if whole else a[2:]) or [DATA]
    found = 0
    for r in rows(data[0]):
        if whole:
            hit = r[0] == want or r[1] == "B" and r[0].rsplit("_", 1)[0] == want
        elif r[1] == "B":
            hit = r[0] == want
        else:
            p, n = want.rsplit("_", 1) if "_" in want else (want, "0")
            hit = p == r[0] + "W" and int(n) == r[2][1] or p == r[0] + "S" and r[2][5] <= int(n) < r[2][5] + r[3]
        if hit:
            for m, t in make(r):
                if whole or m == want:
                    os.makedirs(out, exist_ok=True)
                    with open(os.path.join(out, m + ".lean"), "w", encoding="utf-8") as f:
                        f.write(t)
                    found += 1
    if not found:
        sys.exit("no such module: " + want)


if __name__ == "__main__":
    main()
