"""strips.py: the Lean texts that belong to one tree on a strip chart.

  XD, XDp0, XDp1 ..  the tree in four whole numbers: digits of the portions, their boxes, a record for each portion, the portions below
  XC0, XC1 ..        the kernel's checks, each for some portions in a row
  XG                 from the checks to the statement about the whole box

The numbers are too long for one line, so they are written in literals of 8192 hexadecimal digits that are put together again by a balanced tree of shifts.  There are three ways:
one module XD with everything ("one"), literals in modules of their own ("parts"), and numbers cut into blocks that are found by their place ("blocks").  A few small strips are
written in older ways: literals of 65536 digits put together in a row ("row"), a balanced tree with every literal shifted to its own place ("places"); in some of them XG takes up the
checks one by one.
The running text of the files stands in data/forms; {{..}} marks the places that are filled here.
"""
import re

import cut_trees

LITERAL = 8192
BLOCKS = (("ts", 131072), ("bs", 120 * 1024), ("ks", 32 * 4096), ("cs", 12 * 8192))        # digits of a block
ROOM = 24000000          # signs in one module of literals
MARK = re.compile(r"\{\{([^{}]*)\}\}")


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def literals_in_a_row(name, digits):
    """the older way: literals of 65536 digits"""
    digits = digits.lstrip("0") or "0"
    if len(digits) <= 65536:
        return ["noncomputable def %s : Nat := 0x%s" % (name, digits)]
    row = [digits[max(0, e - 65536):e].lstrip("0") or "0" for e in range(len(digits), 0, -65536)]
    return ["noncomputable def %s_p%d : Nat := 0x%s" % (name, j, p) for j, p in enumerate(row)] + [
        "noncomputable def %s : Nat := %s" % (name, " ||| ".join("(%s_p%d <<< %d)" % (name, j, 262144 * j) if j else name + "_p0" for j in range(len(row))))]


def literals(name, digits, places=False):
    """lines with the literals of a number, and the line that puts them together (places: with every literal shifted to its own place)"""
    digits = digits.lstrip("0") or "0"
    if len(digits) <= LITERAL:
        return [], ["noncomputable def %s : Nat := 0x%s" % (name, digits)]
    row = [digits[max(0, e - LITERAL):e].lstrip("0") or "0" for e in range(len(digits), 0, -LITERAL)]

    def tree(lo, hi):
        if hi - lo == 1:
            return "%s_p%d" % (name, lo)
        m = (lo + hi) // 2
        return "(%s ||| (%s <<< %d))" % (tree(lo, m), tree(m, hi), 4 * LITERAL * (m - lo))

    def tree_of_places(lo, hi):
        if hi - lo == 1:
            return "(%s_p%d <<< %d)" % (name, lo, 4 * LITERAL * lo) if lo else name + "_p0"
        m = (lo + hi) // 2
        return "(%s ||| %s)" % (tree_of_places(lo, m), tree_of_places(m, hi))
    if places:
        tree = tree_of_places
    return ["noncomputable def %s_p%d : Nat := 0x%s" % (name, j, p) for j, p in enumerate(row)], ["noncomputable def %s : Nat := %s" % (name, tree(0, len(row)))]


def weight(d):
    """the cost of a portion: 1 for every test, .05 for every mark, added up in the order of the tree"""
    below = []
    for i, j, k in reversed(cut_trees.nodes(d)):
        c = d[i]
        if k == 2:
            a = below.pop()
            below.append(a + below.pop())
        elif k == 1:
            below.append(1.0 + below.pop())
        else:
            below.append(0.05 if c == "7" else 0.0)
    return below[0]


class Strip:
    def __init__(self, name, way, forms, chart, numbers, most, box, digits, room=32, most_weight=16.0, a_file=25, together="levels", split=()):
        """way: one, parts or blocks; forms: running texts of XD, XDp, XC, XG; chart: its name; numbers: the six numbers of the test; most: leaves a portion at most; room: portions a check at most (0: any number); together: how XG puts the checks together: one by one ("one by one"), 64 at a time ("blocks"), and 64 of these blocks at a time, too ("levels");
        split: numbers of the files XC whose checks were too heavy: there a check of more than 32 portions is dealt out to several of nearly the same size, and put together at once"""
        self.name, self.way, self.forms, self.chart, self.numbers, self.most, self.box, self.a_file, self.together, self.split = name, way, forms, chart, numbers, most, box, a_file, together, set(split)
        self.portions, _ = cut_trees.portions(digits, box, 255, most)
        n = len(self.portions)
        cost = {}
        w = []
        for p in self.portions:
            if p[0] not in cost:
                cost[p[0]] = weight(p[0])
            w.append(cost[p[0]])
        self.checks, s = [], 0
        while s < n:
            c, a = 0, 0.0
            while s + c < n and (c == 0 or (a + w[s + c] <= most_weight and (not room or c < room))):
                a += w[s + c]
                c += 1
            self.checks.append((s, c, a))
            s += c
        kinds = {}
        kills = marks = 0
        for p in self.portions:
            if p[0] not in kinds:
                t = [p[0][i] for i, _, _ in cut_trees.nodes(p[0])]
                kinds[p[0]] = t.count("5"), t.count("7")
            kills += kinds[p[0]][0]
            marks += kinds[p[0]][1]
        self.files = (len(self.checks) + a_file - 1) // a_file
        self.head = ("strip chart %s, root box %s, %d chunks (<= %d leaves), %d declarations (weight <= %s), %d kill leaves, %d region leaves; kn/kd %s/%s, r12 %s, rq %s, T0 %s/%s"
                     % ((chart, list(box), n, most, len(self.checks), most_weight, kills, marks) + tuple(numbers)))
        self.values = {"name": name, "chart": chart, "head": self.head, "test": " ".join("(%s)" % x if x[0] == "-" else x for x in numbers), "n": str(n), "checks": str(len(self.checks)), "files": str(self.files)}

    def four(self):
        """the four numbers, digits in the order of the text (highest first); with blocks: no portion goes over the end of a block"""
        digits, at, first, records, below, k = [], 0, [], [], [], 0
        block = BLOCKS[0][1]
        for d, _, labels, further in self.portions:
            if self.way == "blocks" and at % block + len(d) > block:
                digits.append("0" * (block - at % block))
                at += block - at % block
            records.append("%06x%04x%010x%02x%010x" % (len(d), len(further), k, labels, at))
            digits.append(d)
            at += len(d)
            below += further
            k += len(further)
        boxes = [2 * x if x >= 0 else -2 * x - 1 for p in self.portions for x in p[1]]
        return ["".join(digits)[::-1], "".join(["%012x" % x for x in reversed(boxes)]), "".join(reversed(records)), "".join(["%02x%010x" % (self.portions[c][2], c) for c in reversed(below)])]

    def modules_of_numbers(self):
        """XD and the modules of literals"""
        plain, top = [], []
        if self.way == "blocks":
            for (name, size), digits in zip(BLOCKS, self.four()):
                row = [digits[max(0, e - size):e] for e in range(len(digits), 0, -size)] or ["0"]
                for j, r in enumerate(row):
                    a, b = literals("%s_b%d" % (name, j), r)
                    plain.append(a + b)

                def tree(lo, hi):
                    if hi - lo == 1:
                        return "%s_b%d" % (name, lo)
                    m = (lo + hi) // 2
                    return "(cond (Nat.blt j %d) %s %s)" % (m, tree(lo, m), tree(m, hi))
                top.append("noncomputable def %s (j : Nat) : Nat := %s" % (name, tree(0, len(row))))
        elif self.way == "row":
            for (name, _), digits in zip(BLOCKS, self.four()):
                top += literals_in_a_row(name, digits)
        else:
            for (name, _), digits in zip(BLOCKS, self.four()):
                a, b = literals(name, digits, self.way == "places")
                plain += [[x] for x in a]
                top += b if self.way == "parts" else a + b
        out = {}
        if self.way in ("parts", "blocks"):
            groups, now, room = [], [], 0
            for r in plain:
                size = sum(len(x) + 1 for x in r)
                if self.way == "parts":
                    size -= 1
                if now and room + size > ROOM:
                    groups.append(now)
                    now, room = [], 0
                now += r
                room += sum(len(x) + 1 for x in r)
            if now:
                groups.append(now)
            for k, g in enumerate(groups):
                out["Dp%d" % k] = fill(self.forms["Dp"], dict(self.values, k=str(k), modules=str(len(groups)), lines="".join(x + "\n" for x in g)))
            self.values["modules"] = str(len(groups))
            self.values["imports"] = "".join("import %sDp%d\n" % (self.name, k) for k in range(len(groups)))
        out["D"] = fill(self.forms["D"], dict(self.values, lines="".join(x + "\n" for x in top)))
        return out

    def check_file(self, i):
        a = i * self.a_file
        row = self.checks[a:a + self.a_file]
        t = self.values["test"]
        lines = fill(self.forms["split"], {"i": str(i)}) if i in self.split else ""
        for d, (s, c, _) in enumerate(row, a):
            if c <= 32 or i not in self.split:
                lines += "kcheck ch_%d : okRange %s ts bs ks cs M %d %d\n" % (d, t, s, c)
                continue
            n = (c + 31) // 32
            sizes = [c // n + (k < c % n) for k in range(n)]
            term, z = "ch_%d_s0" % d, 0
            for k, q in enumerate(sizes):
                lines += "kcheck ch_%d_s%d : okRange %s ts bs ks cs M %d %d\n" % (d, k, t, s + z, q)
                if k:
                    term = "(okRange_app_c%d %s ts bs ks cs M %d %d %d %s ch_%d_s%d)" % (i, t, s, z, q, term, d, k)
                z += q
            lines += "theorem ch_%d : okRange %s ts bs ks cs M %d %d = true :=\n  %s\n" % (d, t, s, c, term)
        return fill(self.forms["C"], dict(self.values, first=str(a), last=str(a + len(row) - 1), begin=str(row[0][0]), end=str(row[-1][0] + row[-1][1] - 1), weight="%.2f" % sum(x for _, _, x in row), lines=lines))

    def statement(self):
        """XG: the checks are put together 64 at a time, then the blocks of them, and so on"""
        v, t = self.values, self.values["test"]
        out, items = [], []
        if self.together == "one by one":
            n = self.checks[0][1]
            out.append("  have r0 : okRange %s ts bs ks cs M 0 %d = true := ch_0" % (t, n))
            for d, (_, c, _) in enumerate(self.checks[1:], 1):
                out.append("  have r%d : okRange %s ts bs ks cs M 0 %d = true := okRange_app %s ts bs ks cs M 0 %d %d r%d ch_%d" % (d, t, n + c, t, n, c, d - 1, d))
                n += c
            whole = "r%d" % (len(self.checks) - 1)

        def chain(row):
            """row: (name, first portion, number of portions)"""
            term, n = row[0][0], row[0][2]
            for name, _, c in row[1:]:
                term = "(okRange_app %s ts bs ks cs M %d %d %d %s %s)" % (t, row[0][1], n, c, term, name)
                n += c
            return term, n
        checks = [("ch_%d" % d, s, c) for d, (s, c, _) in enumerate(self.checks)] if not out else []
        for b in range(0, len(checks), 64):
            row = checks[b:b + 64]
            term, n = chain(row)
            out.append("theorem blk_%d : okRange %s ts bs ks cs M %d %d = true :=\n  %s\n" % (len(items), t, row[0][1], n, term))
            items.append(("blk_%d" % len(items), row[0][1], n))
        level = 2
        while len(items) > 64 and self.together == "levels":
            further = []
            for b in range(0, len(items), 64):
                row = items[b:b + 64]
                term, n = chain(row)
                name = "sup%d_%d" % (level, len(further))
                out.append("theorem %s : okRange %s ts bs ks cs M %d %d = true :=\n  %s\n" % (name, t, row[0][1], n, term))
                further.append((name, row[0][1], n))
            items, level = further, level + 1
        if items:
            whole = chain(items)[0]
        ends = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4")
        box = "{ " + ", ".join("%s := %s" % (e, "(%d)" % x if x < 0 else x) for e, x in zip(ends, self.box)) + " }"
        q = ["(%s)" % x if x[0] == "-" else x for x in self.numbers]
        return fill(self.forms["G"], dict(v, imports="".join("import %sC%d\n" % (self.name, k) for k in range(self.files)), blocks="".join(x + "\n" for x in out), whole=whole, box=box, kn=q[0], kd=q[1], r12=q[2], rq=q[3], tr=q[4], tk=q[5]))
