"""zoom_texts.py: the Lean texts that belong to the trees of cuts of one name X (some hundred up to some ten thousand boxes).

  X          the trees in eight long whole numbers and the functions that read them
  XK0, XK1   the kernel's checks: check number j stands in file j mod (number of files)
  XGlue      from the checks to the statement about every box
  XFinal     the same under the names that other files use
  XEqP0 ..   the boxes are those of a table of another file, 1,024 for each of these files; XEq puts them together

The running text of the files stands in data/forms; {{..}} marks the places that are filled here.
"""
import re

import cut_trees

KIT = "Smale6AllMasses.CaseIpB2.NSO2.SlabK."
MARK = re.compile(r"\{\{([^{}]*)\}\}")
PIECE = 16384          # a number with more hexadecimal digits than this is written in pieces of this length
SEGMENT = 256          # checks, or boxes, that one theorem takes up
PART = 1024            # boxes for each file XEqP..


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def field(x):
    return 2 * x if x >= 0 else -2 * x - 1


def number(row, width):
    """fields of the same width, the first one lowest, as hexadecimal digits"""
    return "".join(["%0*x" % (width, x) for x in reversed(row)]).lstrip("0") or "0"


def definition(name, digits):
    """a long number is put together from its pieces, half by half"""
    if len(digits) <= PIECE:
        return "noncomputable def %s : Nat := 0x%s\n" % (name, digits)
    row = [digits[max(0, e - PIECE):e] for e in range(len(digits), 0, -PIECE)]

    def join(a, b):
        if b - a == 1:
            return "%s_p%d" % (name, a)
        m = (a + b) // 2
        return "(%s + (%s <<< %d))" % (join(a, m), join(m, b), 4 * PIECE * (m - a))
    return "".join(["noncomputable def %s_p%d : Nat := 0x%s\n" % (name, i, r.lstrip("0") or "0") for i, r in enumerate(row)]) + "noncomputable def %s : Nat :=\n  %s\n" % (name, join(0, len(row)))


def forest(roots, most):
    """the portions of all trees, and the number of the first portion of each"""
    portions, tops = [], []
    for box, digits in roots:
        base = len(portions)
        tops.append(base)
        portions += [(d, b, l, [base + c for c in below]) for d, b, l, below in cut_trees.portions(digits, box, 255, most)[0]]
    return portions, tops


def numbers(portions, tops, roots):
    first, below, places, at = [], [], [], 0
    for d, _, _, further in portions:
        first.append(at)
        at += len(d)
        places.append(len(below))
        below.append(len(further))
        below += further
    row = (("tslab", "".join([p[0] for p in portions])[::-1].lstrip("0") or "0"), ("bslab", number([field(x) for p in portions for x in p[1]], 12)), ("oslab", number(first + [at], 8)),
           ("aslab", number([p[2] for p in portions], 2)), ("kslab", number(below, 8)), ("koslab", number(places, 8)), ("rslab", number(tops, 8)),
           ("rbslab", number([field(x) for box, _ in roots for x in box], 12)))
    return "".join([definition(k, d) for k, d in row])


LEAVES = {}


def leaves(digits):
    n = LEAVES.get(digits)
    if n is None:
        n = LEAVES[digits] = sum(k == 0 for _, _, k in cut_trees.nodes(digits))
    return n


def counts(portions, most):
    """portions of each check: as many as have at most `most` leaves together"""
    out, c, n = [], 0, 0
    for p in portions:
        m = leaves(p[0])
        if c and n + m > most:
            out.append(c)
            c = n = 0
        c += 1
        n += m
    return out + [c]


def ranges(row):
    out, a = [], 0
    for c in row:
        out.append((a, c))
        a += c
    return out


def chain(row, total, name, check):
    """row: (number of the check, (first, count)); the checks taken up one after the other"""
    return "".join(["(%sranges_cons (T := %d) %d %d %s_%d\n    " % (KIT, total, a, n, name, j) for j, (a, n) in row]) + "(%sranges_nil (okAt := %s) %d)" % (KIT, check, total) + ")" * len(row)


def joined(names, join):
    s = names[-1]
    for n in reversed(names[:-1]):
        s = "(%s %s %s)" % (join, n, s)
    return s


def segments(row, total, seg, name, check, variable):
    """a theorem for each SEGMENT of the checks"""
    out = []
    for i in range(0, len(row), SEGMENT):
        r = row[i:i + SEGMENT]
        e = min(total, sum(r[-1][1]))
        out.append("theorem %s_%d : forall %s, %d <= %s -> %s < %d -> %s %s = true :=\n  %s\n\n" % (seg, i // SEGMENT, variable, r[0][1][0], variable, variable, e, check, variable, chain(r, e, name, check)))
    return "".join(out)


class Zoom:
    def __init__(self, name, row, boxes, files, target):
        """row: portions of each check; boxes: number of the boxes; files: number of files XK..; target: the table of boxes of another file"""
        self.name, self.boxes, self.files, self.target = name, boxes, files, target
        self.checks = list(enumerate(ranges(row)))
        self.first_boxes = [(j, (a, min(SEGMENT, boxes - a))) for j, a in enumerate(range(0, boxes, SEGMENT))]
        self.n = sum(row)

    def values(self):
        return {"name": self.name, "boxes": str(self.boxes), "n": str(self.n), "checks": str(len(self.checks)), "all": str(len(self.checks) + (len(self.first_boxes) - 1) // SEGMENT + 1), "last check": str(len(self.checks) - 1),
                "files": str(self.files), "last file": str(self.files - 1), "target": self.target, "zone": self.name[4:]}

    def part(self, form, p):
        lines = ["kcheck %s_%d : %sokRangeG %s %d %d\n" % (n, j, KIT, k, a, c) for n, k, row in (("ch", "okAt", self.checks), ("rr", "okRoot", self.first_boxes)) for j, (a, c) in row[p::self.files]]
        return fill(form, dict(self.values(), p=str(p), lines="".join(lines)))

    def glue(self, form):
        k, m = (len(self.checks) - 1) // SEGMENT + 1, (len(self.first_boxes) - 1) // SEGMENT + 1
        return fill(form, dict(self.values(), imports="".join(["import %sK%d\n" % (self.name, p) for p in range(self.files)]), segments=segments(self.checks, self.n, "seg", "ch", "okAt", "k"),
                               joined=joined(["seg_%d" % i for i in range(k)], "seg_join"), **{"root segments": segments(self.first_boxes, self.boxes, "rseg", "rr", "okRoot", "i"), "joined roots": joined(["rseg_%d" % i for i in range(m)], "seg_join")}))

    def equal(self, form, p):
        """boxes 1024 p .. of the table"""
        out, names = [], []
        end = min(self.boxes, PART * (p + 1))
        for a in range(PART * p, end, SEGMENT):
            e = min(end, a + SEGMENT)
            names.append("eq_seg_%d" % a)
            out.append("theorem eq_seg_%d : forall k, %d <= k -> k < %d -> rootBox k = %s (k) := by\n  have h : forall j, j < %d -> rootBox (%d + j) = %s ((%d + j)) := by decide +kernel\n  intro k h1 h2\n  have h3 := h (k - %d) (by omega)\n"
                       "  rwa [show %d + (k - %d) = k by omega] at h3\n\n" % (a, a, e, self.target, e - a, a, self.target, a, a, a, a))
        return fill(form, dict(self.values(), p=str(p), segments="".join(out), **{"from": str(PART * p), "to": str(end), "joined": joined(names, "eq_join_p%d" % p)}))

    def all_equal(self, form):
        k = (self.boxes - 1) // PART + 1
        return fill(form, dict(self.values(), imports="".join(["import %sEqP%d\n" % (self.name, p) for p in range(k)]), joined=joined(["eq_part_%d" % p for p in range(k)], "eq_join")))
