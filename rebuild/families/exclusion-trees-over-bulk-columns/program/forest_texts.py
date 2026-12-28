"""forest_texts.py: the Lean texts that belong to one or more trees of cuts.

  X                  the trees in some long whole numbers, the functions that read them, and the kernel's checks of the portions
  XGlue              from the checks to the statement about the box of every tree
  XD, XP000, XP001   where the checks would be too many for one file: the numbers alone in XD, and a file for each part of the checks
  G..                a small tree above some of these boxes: from the statements about its parts to the statement about the whole box
  other names        XGlue of many X one after the other in one file

The running text of the files stands in data/forms; {{..}} marks the places that are filled here.
"""
import re

import cut_trees

KIT = "Smale6AllMasses.CaseIpB2.NSO2.SlabK."
CERT = "Smale6AllMasses.CaseIpB2.NSO2.SlabCert."
GROUP = "Smale6AllMasses.CaseIpB2.NSVGZ.Prod."
MARK = re.compile(r"\{\{([^{}]*)\}\}")
PLACE = re.compile(r"\d+$")
PARTS = 65536          # in some files a number with more digits than this is written in parts of this length
SEGMENT = 64           # in some files the portions stand in groups of 64, with six small numbers for each group
ENDS = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4")


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def field(x):
    return 2 * x if x >= 0 else -2 * x - 1


def number(row, width):
    """fields of the same width, the first one lowest, as hexadecimal digits"""
    return "".join(["%0*x" % (width, x) for x in reversed(row)]).lstrip("0") or "0"


def definition(name, digits, word="def"):
    if len(digits) <= PARTS:
        return "%s %s : Nat := 0x%s\n" % (word, name, digits)
    row = [digits[max(0, e - PARTS):e] for e in range(len(digits), 0, -PARTS)]
    whole = "%s_c%d" % (name, len(row) - 1)
    for i in range(len(row) - 2, -1, -1):
        whole = "((%s <<< %d) + %s_c%d)" % (whole, 4 * PARTS, name, i)
    return "".join("%s %s_c%d : Nat := 0x%s\n" % (word, name, i, r) for i, r in enumerate(row)) + "%s %s : Nat := %s\n" % (word, name, whole)


LEAVES = {}


def leaves(digits):
    n = LEAVES.get(digits)
    if n is None:
        n = LEAVES[digits] = sum(k == 0 for _, _, k in cut_trees.nodes(digits))
    return n


def chain(row, total, name, check):
    """row: (first, number); the checks taken up one after the other"""
    return ("".join(["(%sranges_cons (T := %d) %d %d %s_%d\n    " % (KIT, total, a, n, name, j) for j, (a, n) in row]) + "(%sranges_nil (okAt := %s) %d)" % (KIT, check, total) + ")" * len(row))


def choice(name, one, n):
    """the function that takes one of n numbers, by halving"""
    def go(a, b):
        if b - a == 1:
            return "%s_%d" % (one, a)
        m = (a + b) // 2
        return "(bif Nat.blt s %d then %s else %s)" % (m, go(a, m), go(m, b))
    return "noncomputable def %s (s : Nat) : Nat := %s\n" % (name, go(0, n))


class Forest:
    def __init__(self, name, style, roots, pieces=0):
        """style: forms (X or XD; XGlue; XP000 ..), leaves a portion at most, leaves a check at most (0: every check has the same number of portions), portions a check, roots a check, qc;
        roots: (box, open labels, digits) for each tree; pieces: number of files XP000 .."""
        self.name, self.roots, self.pieces = name, roots, pieces
        self.form, self.glue_form, self.piece_form, self.most, self.room, self.step, self.roots_a_check, self.qc = style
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
        return dict(name=self.name, place=str(int(place.group())) if place else "", roots=str(len(self.roots)), n=str(self.n), most=str(self.most), checks=str(len(self.ranges)), room=str(self.room), step=str(self.step),
                    **{"root checks": str(len(self.root_ranges)), "roots a check": str(self.roots_a_check), "leaves": str(sum(self.leaves)), "qc": str(self.qc), "pieces": str(self.pieces)})

    def numbers(self):
        first, below, places, at = [], [], [], 0
        for d, _, _, further in self.portions:
            first.append(at)
            at += len(d)
            places.append(len(below))
            below.append(len(further))
            below += further
        if self.roots_a_check:
            first.append(at)
        return {"tslab": "".join([p[0] for p in self.portions])[::-1].lstrip("0") or "0", "bslab": number([field(x) for p in self.portions for x in p[1]], 12), "oslab": number(first, 8),
                "aslab": number([p[2] for p in self.portions], 2), "kslab": number(below, 8), "koslab": number(places, 8), "rslab": number(self.tops, 8),
                "rbslab": number([field(x) for box, _, _ in self.roots for x in box], 12)}

    def segments(self):
        """the same numbers for each group of 64 portions, and the functions that find the group"""
        row = []
        count = (self.n + SEGMENT - 1) // SEGMENT
        for s in range(count):
            part = self.portions[s * SEGMENT:(s + 1) * SEGMENT]
            first, below, places, at = [], [], [], 0
            for d, _, _, further in part:
                first.append(at)
                at += len(d)
                places.append(len(below))
                below.append(len(further))
                below += further
            for k, d in (("tg", "".join([p[0] for p in part])[::-1].lstrip("0") or "0"), ("og", number(first + [at], 8)), ("bg", number([field(x) for p in part for x in p[1]], 12)),
                         ("ag", number([p[2] for p in part], 2)), ("kg", number(below, 8)), ("ks", number(places, 8))):
                row.append(definition("%s_%d" % (k, s), d, "noncomputable def"))
        return "".join(row + [choice(f, k, count) for f, k in (("tS", "tg"), ("oS", "og"), ("bS", "bg"), ("aS", "ag"), ("kS", "kg"), ("jS", "ks"))])

    def lines(self, first=0, last=None, roots=True):
        r = "".join(["kcheck ch_%d : %sokRangeG okAt %d %d\n" % (j, KIT, a, n) for j, (a, n) in enumerate(self.ranges[first:last], first)])
        return r + ("".join(["kcheck rr_%d : %sokRangeG okRoot %d %d\n" % (j, KIT, a, n) for j, (a, n) in enumerate(self.root_ranges)]) if roots else "")

    def base(self):
        v = self.values()
        s = self.numbers()
        v.update(s)
        for w in ("def", "noncomputable def"):
            if "{{" + w + " " in self.form:
                v.update({w + " " + k: definition(k, d, w) for k, d in s.items()})
        if "{{segments}}" in self.form:
            v["segments"] = self.segments()
        v["lines"] = "" if self.pieces else self.lines()
        if "{{chain" in self.form:                # here X holds the statement too
            v.update(self.chains())
        return fill(self.form, v)

    def chains(self):
        total = self.ranges[-1][0] + self.ranges[-1][1]
        return {"chain": chain(list(enumerate(self.ranges)), total, "ch", "okAt"),
                "chain of roots": chain(list(enumerate(self.root_ranges)), len(self.root_ranges) * self.roots_a_check, "rr", "okRoot")}

    def bounds(self, p):
        """the checks of file XP number p: first, last + 1; its portions: first, last + 1"""
        a, b = p * len(self.ranges) // self.pieces, (p + 1) * len(self.ranges) // self.pieces
        return a, b, self.ranges[a][0], sum(self.ranges[b - 1])

    def piece(self, p):
        a, b, s, e = self.bounds(p)
        v = self.values()
        v.update({"p": str(p), "first check": str(a), "last check": str(b - 1), "from": str(s), "to": str(e), "and roots": "" if p else " + %d root ranges" % len(self.root_ranges),
                  "lines": self.lines(a, b, not p), "chain": chain(list(enumerate(self.ranges))[a:b], e, "ch", "okAt")})
        return fill(self.piece_form, v)

    def cases(self):
        """a portion lies in one of the files XP000 .."""
        row = []
        for p in range(self.pieces):
            low = "(Nat.le_of_not_lt h%d)" % (p - 1) if p else "(Nat.zero_le k)"
            row.append("  if h%d : k < %d then pk_%d k %s h%d else\n" % (p, self.bounds(p)[3], p, low, p) if p < self.pieces - 1 else "  pk_%d k %s (Nat.lt_of_lt_of_le hk (by decide))\n" % (p, low))
        return "".join(row)

    def glue(self):
        v = self.values()
        v.update(self.chains())
        if self.pieces:
            v["cases"] = self.cases()
        v["imports"] = "".join(["import %sP%03d\n" % (self.name, p) for p in range(self.pieces)]) or "import %s\n" % self.name
        return fill(self.glue_form, v)

    def text(self, end):
        """end: what follows the name of the trees in the name of the module"""
        return self.glue() if end == "Glue" else self.base() if end in ("", "D") else self.piece(int(end[1:]))


def group_tree(digits):
    row = iter(digits)

    def go():
        c = next(row)
        return ".ext" if c == "8" else "(.split %s %s %s)" % (c, go(), go())
    return go()


def group(name, form, box, tree, words, members):
    """members: (name, number of the tree in it, or None where the member is a group itself, which of the words stands behind it in the proof)"""
    imports = []
    for x, i, _ in members:
        y = x if i is None else x + "Glue"
        if y not in imports:
            imports.append(y)
    proof = "    " + "".join(["(And.intro (%s)\n      " % ("%s%s.ok %s" % (GROUP, x, words[w]) if i is None else "%s%s.rootsOK_%s %s %d (by decide)" % (CERT, x, x, words[w], i))
                              for x, i, w in members]) + "(True.intro)" + ")" * len(members)
    boxes = "    [" + ",\n     ".join(["%s%s.gbox" % (GROUP, x) if i is None else "%s%s.rootBoxR %d" % (CERT, x, i) for x, i, _ in members]) + "]"
    return fill(form, {"name": name, "box": "{ " + ", ".join("%s := %d" % e for e in zip(ENDS, box)) + " }", "tree": group_tree(tree), "list": boxes, "proof": proof,
                       "imports": "".join("import %s\n" % x for x in imports), "count": str(len(members))})


def batch(name, form, units):
    """units: (X, number of its checks, portions a check, running text of its part)"""
    m = re.search(r"\{\{units (\d+)\}\}", form)
    parts = [fill(f, {"name": x, "chain": chain([(j, (j * step, step)) for j in range(n)], n * step, "ch", "okAt")}) for x, n, step, f in units]
    return fill(form[:m.start()], {"name": name, "count": str(len(units)), "imports": "".join("import %s\n" % u[0] for u in units)}) + ("\n" * int(m.group(1))).join(parts) + form[m.end():]
