"""forest_texts.py: the Lean texts that belong to the trees of cuts of one module.

  X            the trees in some long whole numbers, the functions that read them, and the kernel's checks of the portions
  XP0, XP1 ..  where the checks would be too many for one file: a file for each part of them
  XGlue        from the checks to the statement about the box of every tree
  .._MG<n>     this last part for some forty X one after the other

The running text of the files stands in data/forms; {{..}} marks the places that are filled here.
"""
import re

import cut_trees

KIT = "Smale6AllMasses.CaseIpB2.NSO2.SlabK."
MARK = re.compile(r"\{\{([^{}]*)\}\}")
PLACE = re.compile(r"[BJ](\d+)[A-Z]?$")      # the number in the name that the text needs too
REFINED = re.compile(r"(?<=CON3W[mp])K")      # CON3WpK5G3: the name of the smaller trees that take its place
GROUP = 512            # in some files the portions stand in groups of so many, with six numbers for each group
END = " k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))"
ALL = "theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>\n  "
SLABS = ("tslab", "bslab", "oslab", "aslab", "kslab", "koslab")
STEP = """theorem blk_cons_g {okAt : Nat -> Bool} {T : Nat} (s c : Nat) (hb : forall k, s <= k -> k < s + c -> okAt k = true)
    (rest : forall k, s + c <= k -> k < T -> okAt k = true) : forall k, s <= k -> k < T -> okAt k = true := by
  intro k h1 h2
  by_cases hk : k < s + c
  · exact hb k h1 hk
  · exact rest k (by omega) h2

"""


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def field(x):
    return 2 * x if x >= 0 else -2 * x - 1


def number(row, width):
    """fields of the same width, the first one lowest, as hexadecimal digits"""
    return "".join(["%0*x" % (width, x) for x in reversed(row)]).lstrip("0") or "0"


LEAVES = {}


def leaves(digits):
    n = LEAVES.get(digits)
    if n is None:
        n = LEAVES[digits] = sum(k == 0 for _, _, k in cut_trees.nodes(digits))
    return n


def chain(row, total, name, check, between="\n    "):
    """row: (number of the check, (first, count)); the checks taken up one after the other"""
    return "".join(["(%sranges_cons (T := %d) %d %d %s_%d%s" % (KIT, total, a, n, name, j, between) for j, (a, n) in row]) + "(%sranges_nil (okAt := %s) %d)" % (KIT, check, total) + ")" * len(row)


def slabs(portions, wide, end=True):
    """the six numbers of some portions; end: with the place behind the last digit"""
    first, below, places, at = [], [], [], 0
    for d, _, _, further in portions:
        first.append(at)
        at += len(d)
        places.append(len(below))
        below.append(len(further))
        below += further
    return {"tslab": "".join([p[0] for p in portions])[::-1].lstrip("0") or "0", "bslab": number([field(x) for p in portions for x in p[1]], wide), "oslab": number(first + [at] * end, 8),
            "aslab": number([p[2] for p in portions], 2), "kslab": number(below, 8), "koslab": number(places, 8)}


def all_checks(ranges, n, way="one"):
    """from the checks to one theorem about every portion"""
    row = list(enumerate(ranges))
    if way == "tail":
        out = []
        last = (len(row) - 1) // 400
        for j in range(last, -1, -1):
            r = row[400 * j:400 * j + 400]
            t = chain(r, n, "ch", "okAt", "\n  ")
            if j < last:
                t = t[:t.rindex("(" + KIT)] + "allK_t%d" % (j + 1) + ")" * len(r)
            out.append("theorem allK_t%d : forall k, %d <= k -> k < %d -> okAt k = true :=\n  %s\n\n" % (j, r[0][1][0], n, t))
        return "".join(out) + ALL + "allK_t0" + END
    if way == "blocks":
        out, steps = [STEP], []
        for j in range((n + 1999) // 2000):
            r = [q for q in row if q[1][0] // 2000 == j]
            a, e = r[0][1][0], sum(r[-1][1])
            out.append("theorem allK_b%d : forall k, %d <= k -> k < %d -> okAt k = true :=\n  %s\n\n" % (j, a, e, chain(r, e, "ch", "okAt", "\n  ")))
            steps.append("(blk_cons_g (T := %d) %d %d allK_b%d\n  " % (n, a, e - a, j))
        return "".join(out) + ALL + "".join(steps) + "(%sranges_nil (okAt := okAt) %d)" % (KIT, n) + ")" * len(steps) + END
    return ALL + chain(row, n, "ch", "okAt") + END


class Forest:
    def __init__(self, name, style, roots, pieces, index=None):
        """style: forms (X, XP.., XGlue); leaves a portion at most; leaves a check at most (0: every check has the same number of portions); that number; first boxes a check (0: one tree, no checks of it); qc; hexadecimal digits a bound of a box; 1 where the numbers stand in groups;
        how the checks are dealt out to the files XP.. (even: the same number for each, one more for the first ones; else the largest number of leaves; none: X has no checks);
        how the joining file takes up the checks (one: in a row; tail: 400 a theorem, each one with the next behind it; blocks: those of 2,000 portions a theorem); boxes a module (0: as many as there are trees).
        roots: (box, open labels, digits) for each tree; pieces: number of files XP..; index: the numbers of the boxes, where some boxes of the module have no tree here"""
        self.name, self.roots, self.pieces, self.index = name, roots, pieces, index
        self.form, self.piece_form, self.glue_form, self.most, self.room, self.step, self.roots_a_check, self.qc, self.wide, self.grouped, self.deal, self.way, self.block = style
        self.portions, self.tops = [], []
        for box, labels, digits in roots:
            base = len(self.portions)
            self.tops.append(base)
            row, _ = cut_trees.portions(digits, box, labels, self.most)
            self.portions += [(d, b, l, [base + c for c in below]) for d, b, l, below in row] if base else row
        self.n = len(self.portions)
        self.leaves = [leaves(p[0]) for p in self.portions]
        if self.room:
            self.ranges, a, n = [], 0, 0
            for k, m in enumerate(self.leaves):
                if k > a and n + m > self.room:
                    self.ranges.append((a, k - a))
                    a, n = k, 0
                n += m
            self.ranges.append((a, self.n - a))
        else:
            self.ranges = [(a, self.step) for a in range(0, self.n, self.step)]
        self.root_ranges = [(a, self.roots_a_check) for a in range(0, len(roots), self.roots_a_check)] if self.roots_a_check else []

    def values(self):
        place = PLACE.search(self.name)
        block = self.block or len(self.roots)
        v = dict(name=self.name, place=str(int(place.group(1))) if place else "", roots=str(len(self.roots)), block=str(block), n=str(self.n), most=str(self.most), checks=str(len(self.ranges)), room=str(self.room),
                 leaves=str(sum(self.leaves)), qc=str(self.qc), pieces=str(self.pieces))
        v.update({"root checks": str(len(self.root_ranges)), "roots a check": str(self.roots_a_check)})
        v["box"] = "Box.mk " + " ".join([str(x) if x >= 0 else "(%d)" % x for x in self.roots[0][0]])
        v["refined"] = REFINED.sub("RK", self.name)
        if self.index:
            first = int(place.group(1)) * block
            v["index"] = "[%s]" % ", ".join(map(str, self.index))
            v["places"] = "[%s]" % ", ".join([str(self.index.index(first + i)) if first + i in self.index else "0" for i in range(block)])
            v["others"] = "[%s]" % ", ".join([str(first + i) for i in range(block) if first + i not in self.index])
        return v

    def numbers(self):
        if not self.grouped:
            s = slabs(self.portions, self.wide, bool(self.roots_a_check))
            return "".join(["def %s : Nat := 0x%s\n" % (k, s[k]) for k in SLABS])
        parts = [slabs(self.portions[a:a + GROUP], self.wide) for a in range(0, self.n, GROUP)]
        out = []
        for k in ("tslab", "oslab", "bslab", "aslab", "kslab", "koslab"):
            out += ["def %s_%d : Nat := 0x%s\n" % (k, i, s[k]) for i, s in enumerate(parts)]
            out.append("def %sG (m : Nat) : Nat := [%s].getD m 0\n" % (k, ", ".join(["%s_%d" % (k, i) for i in range(len(parts))])))
        return "".join(out)

    def lines(self, first=0, last=None):
        return "".join(["kcheck ch_%d : %sokRangeG okAt %d %d\n" % (j, KIT, a, n) for j, (a, n) in enumerate(self.ranges[first:last], first)])

    def base(self):
        v = self.values()
        v["numbers"] = self.numbers() + ("def rslab : Nat := 0x%s\n" % number(self.tops, 8) if self.roots_a_check else "")
        v["root boxes"] = number([field(x) for box, _, _ in self.roots for x in box], self.wide)
        v["lines"] = ("" if self.pieces or self.deal == "none" else self.lines()) + "".join(["kcheck rr_%d : %sokRangeG okRoot %d %d\n" % (j, KIT, a, n) for j, (a, n) in enumerate(self.root_ranges)])
        return fill(self.form, v)

    def bounds(self):
        """the checks of each file XP..: first, last + 1"""
        if self.deal == "even":
            q, r = divmod(len(self.ranges), self.pieces)
            ends = [i * q + min(i, r) for i in range(self.pieces + 1)]
        else:
            ends, n = [0], 0
            for j, (a, c) in enumerate(self.ranges):
                m = sum(self.leaves[a:a + c])
                if j > ends[-1] and n + m > int(self.deal):
                    ends.append(j)
                    n = 0
                n += m
            ends.append(len(self.ranges))
        return list(zip(ends, ends[1:]))

    def piece(self, p):
        a, b = self.bounds()[p]
        v = self.values()
        s, e = self.ranges[a][0], sum(self.ranges[b - 1])
        v.update({"p": str(p), "first check": str(a), "last check": str(b - 1), "from": str(s), "to": str(e), "checks here": str(b - a), "leaves here": str(sum(self.leaves[s:e])), "lines": self.lines(a, b)})
        return fill(self.piece_form, v)

    def all_checks(self):
        return all_checks(self.ranges, sum(self.ranges[-1]), self.way)

    def glue(self):
        v = self.values()
        v["all checks"] = self.all_checks()
        v["chain of roots"] = chain(list(enumerate(self.root_ranges)), len(self.root_ranges) * self.roots_a_check, "rr", "okRoot") if self.roots_a_check else ""
        v["imports"] = "import %s\n" % self.name + "".join(["import %sP%d\n" % (self.name, p) for p in range(self.pieces)])
        return fill(self.glue_form, v)

    def text(self, end):
        """end: what follows the name of the trees in the name of the module"""
        return self.glue() if end == "Glue" else self.piece(int(end[1:])) if end else self.base()


def batch(name, form, part, between, units):
    """units: (X, portions of each of its checks); part: the running text of the part that belongs to one X; between: number of line ends between two parts"""
    parts = []
    for x, counts in units:
        ranges, a = [], 0
        for c in counts:
            ranges.append((a, c))
            a += c
        parts.append(fill(part, {"name": x, "all checks": all_checks(ranges, a), "chain of roots": chain([(0, (0, 64))], 64, "rr", "okRoot")}))
    return fill(form, {"name": name, "count": str(len(units)), "imports": "".join(["import %s\n" % x for x, _ in units]), "parts": ("\n" * between).join(parts)})
