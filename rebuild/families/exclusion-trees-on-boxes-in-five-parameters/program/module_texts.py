"""module_texts.py: the Lean texts that belong to one tree.

  X            the six numbers of the tree and the functions that read them
  XK0, XK1 ..  the kernel's checks of the portions, dealt out in turn
  XJ<..>_<n>   the checks of one such file dealt out once more, where a file was too heavy for the memory of the machine
  XGlue        from the checks to the statement about the whole box
  XPil         the same statement with the box written out

The running text of the files stands in data/forms; {{..}} marks the places that are filled here.
"""
import re

import cut_trees

NAMES = ("tslab", "bslab", "oslab", "aslab", "kslab", "koslab")
KIT = "Smale6AllMasses.CaseIpB2.NSO2.SlabK."
PARTS = 65536          # in a few packages a number with more digits than this is written in parts of this length
MARK = re.compile(r"\{\{([^{}]*)\}\}")


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def definition(name, digits):
    if len(digits) <= PARTS:
        return "def %s : Nat := 0x%s\n" % (name, digits)
    row = [digits[max(0, e - PARTS):e] for e in range(len(digits), 0, -PARTS)]
    whole = "%s_c%d" % (name, len(row) - 1)
    for i in range(len(row) - 2, -1, -1):
        whole = "((%s <<< %d) + %s_c%d)" % (whole, 4 * PARTS, name, i)
    return "".join("def %s_c%d : Nat := 0x%s\n" % (name, i, r) for i, r in enumerate(row)) + "def %s : Nat := %s\n" % (name, whole)


class Tree:
    def __init__(self, name, style, files, labels, box, digits, split=(), other=None):
        """style: the forms of X, XGlue, XPil, XK.., XJ.., then leaves a portion at most, portions a check, and a number that is 0 everywhere here;
        files: number of the files XK.. (0: the checks stand in X itself); split: for each file that was dealt out once more (its name, name of the deal, number of pieces);
        other: where the checks and XGlue were made beside another edition of X: (number of portions, portions a check, {file: form of X that gives its `open` lines; Glue: form of XGlue}), 0 where nothing is different"""
        self.name, self.files, self.box = name, files, box
        self.form, self.glue_form, self.last_form, self.checks_form, self.again_form, self.most, self.step, self.qc = style
        self.parts, leaves = cut_trees.portions(digits, box, labels, self.most)
        self.n = len(self.parts)
        self.leaves = leaves + self.n - 1
        self.counts = str(self.n), str((self.n + self.step - 1) // self.step), str(self.step)
        portions, step, self.opens = other or (0, 0, {})
        self.n, self.step = portions or self.n, step or self.step
        self.checks = (self.n + self.step - 1) // self.step
        self.glue_form = self.opens.get("Glue", self.glue_form)
        self.split = {part: (deal, pieces) for part, deal, pieces in split}
        self.origin = {deal: (part, pieces) for part, deal, pieces in split}

    def lines(self, first=0, step=1):
        return "".join(["kcheck ch_%d : %sokRangeG okAt %d %d\n" % (j, KIT, j * self.step, self.step) for j in range(first, self.checks, step)])

    def base(self):
        v = dict(zip(NAMES, cut_trees.numbers(self.parts)))
        if "{{def " in self.form:
            v.update({"def " + k: definition(k, v[k]) for k in NAMES})
        v.update(name=self.name, most=str(self.most), leaves=str(self.leaves), qc=str(self.qc))
        v["n"], v["m"], v["step"] = self.counts
        v["last file"] = str(self.files - 1)
        v["checks"] = self.lines() if not self.files else ""
        return fill(self.form, v)

    def deal(self, part):
        """first check, step and number of checks of a file K<n> or J<deal>_<n>"""
        if part[0] == "K":
            k = int(part[1:])
            return k, self.files, len(range(k, self.checks, self.files))
        name, i = part[1:].rsplit("_", 1)
        whole, pieces = self.origin[name]
        first, step, n = self.deal(whole)
        return first + int(i) * step, pieces * step, len(range(int(i), n, pieces))

    def part(self, part):
        first, step, _ = self.deal(part)
        v = {"name": self.name, "checks": self.lines(first, step), "opens": "".join(x + "\n" for x in self.opens.get(part, self.form).split("\n") if x.startswith("open "))}
        if part[0] == "K":
            v.update(k=part[1:], files=str(self.files))
            return fill(self.checks_form, v)
        name, k = part[1:].rsplit("_", 1)
        whole, pieces = self.origin[name]
        v.update(k=k, pieces=str(pieces), part=whole, count=str(self.deal(whole)[2]))
        return fill(self.again_form, v)

    def files_of_checks(self):
        """the files with checks in the order of the imports: K0, K1 .., and in the place of a file that was dealt out once more its pieces"""
        def go(part):
            if part not in self.split:
                return [part]
            deal, pieces = self.split[part]
            return [x for i in range(pieces) for x in go("J%s_%d" % (deal, i))]
        return [x for k in range(self.files) for x in go("K%d" % k)]

    def glue(self):
        total = self.checks * self.step
        chain = "".join(["(%sranges_cons (T := %d) %d %d ch_%d\n    " % (KIT, total, j * self.step, self.step, j) for j in range(self.checks)]) + "(%sranges_nil (okAt := okAt) %d)" % (KIT, total) + ")" * self.checks
        imports = "".join("import %s%s\n" % (self.name, x) for x in (self.files_of_checks() if self.files else [""]))
        return fill(self.glue_form, {"name": self.name, "n": str(self.n), "m": str(self.checks), "chain": chain, "imports": imports})

    def last(self):
        ends = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4")
        return fill(self.last_form, {"name": self.name, "box": "{ " + ", ".join("%s := %d" % e for e in zip(ends, self.box)) + " }"})

    def text(self, end):
        """end: what follows the name of the tree in the name of the module"""
        return self.base() if end == "" else self.glue() if end == "Glue" else self.last() if end == "Pil" else self.part(end)
