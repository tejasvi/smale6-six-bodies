"""write_texts.py: the Lean texts of the cells and columns out of their trees.

python3 -I write_texts.py DATA OUT WHAT [LANES]     WHAT = a module, @LIST, all, check, check@LIST

The tables data/trees_NNN.xz: a line with the name of a cell, then a line for each of its modules: the number of its form in data/forms.json and the digits of its tree
(program/tree.py says how to read them); the box follows where no file of the cell stands above the module.  A module that puts others together comes first, then what is
below it, in the order of the open ends of its tree.  "- n" is a certificate with n portions that is not written here.  An empty line ends the cell."""
import hashlib
import json
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forms as F
import tree as X

RULES = ((1, 10 ** 9, 10 ** 9), (1, 32, 10 ** 9), (1, 1, 1))


class Names:
    """the names of the modules of a cell, one after the other as they stand in the tables"""

    def __init__(self, cell):
        self.group, self.running, self.inside = -1, -1, -1
        self.style = "K" if cell.endswith("/K") else "P" if cell.startswith("VQ") else "N"
        self.stem = cell[:-2] if self.style == "K" else cell

    def last(self):
        return self.stem + {"P": "Glue", "N": "Pil", "K": "KC"}[self.style]

    def glue(self):
        self.group += 1
        self.inside = -1
        return self.stem + {"P": "G%03d", "N": "N%03dG", "K": "K%dG"}[self.style] % self.group

    def certificate(self):
        self.running += 1
        self.inside += 1
        if self.style == "P":
            return "%sP%03d" % (self.stem, self.running)
        return self.stem + {"N": "N%03d_m%03d", "K": "K%d_m%d"}[self.style] % (max(self.group, 0), self.inside)


class Cell:
    """a cell: lines = (form or None, digits or number of portions, box or None)"""

    def __init__(self, cell, lines, forms):
        self.names, self.forms, self.node = Names(cell), forms, []
        while len(self.node) < len(lines):
            self.read(lines, None)

    def read(self, lines, box):
        """the module of the next line and all below it, with their names and boxes; returned: its place"""
        i = len(self.node)
        f, d, b = lines[i]
        box = b if box is None else box
        if f is None:
            self.node.append([self.names.certificate(), None, None, box, None, int(d)])
        elif self.forms[f]["kind"] == "cert":
            self.node.append([self.names.certificate(), self.forms[f], d, box, None, 0])
        else:
            x = [self.names.last() if self.forms[f]["kind"] == "last" else self.names.glue(), self.forms[f], d, box, [], 0]
            self.node.append(x)
            for e in X.open_ends(d, box):
                x[4].append(self.read(lines, e))
        return i

    def size(self, i):
        """the number of portions of a certificate"""
        x = self.node[i]
        if x[4] is None and not x[5]:
            x[5] = len(X.portions(x[2], x[3], RULES[x[1]["rule"]])[1])
        return x[5]

    def text(self, i):
        name, f, d, box, below, _ = self.node[i]
        if below is None:
            top, parts, boxes = X.portions(d, box, RULES[f["rule"]])[:3]
            self.node[i][5] = n = len(parts)
            return F.fill(f["text"], (("name", name), ("n", str(n)), ("box", F.box_mk(box)), ("top", X.number(top)), ("trees", ",\n  ".join(["nat_lit 0x" + X.number(p) for p in parts])),
                                      ("boxes", X.box_number(boxes, f["bits"])), ("checks", "".join(["kcheck ch%d : okAt %d\n" % (k, k) for k in range(n)]))))
        b = [(self.node[j][0], self.size(j)) for j in below]
        J = re.search(r"\d+$", self.names.stem)
        return F.fill(f["text"], (("name", name), ("cell", self.names.stem), ("J", str(int(J.group(0))) if J else ""), ("n", str(len(b))), ("box", F.box_mk(box)), ("ends", F.box_ends(box)),
                                  ("top", X.number(d)), ("imports", "".join(["import %s\n" % m for m, _ in b])), ("parts", F.parts_text(f, b) if "part" in f else ""), ("all", F.upper_text(f, b))))


def cells_of(text):
    """the cells of a table: name and lines"""
    for block in text.split("\n\n"):
        L = block.strip("\n").split("\n")
        if L and L[0]:
            out = []
            for l in L[1:]:
                a = l.split(" ")
                out.append((None if a[0] == "-" else int(a[0]), a[1], tuple(map(int, a[2:])) if len(a) > 2 else None))
            yield L[0], out


def cell_of(module):
    """the cell to which a module belongs by its name, or None"""
    x = re.fullmatch(r"(VQ2\w+J\d+)(?:G\d+|Glue)", module) or re.fullmatch(r"(\w+?)(?:N\d+(?:_m\d+|G)|Pil)", module)
    if x:
        return x.group(1)
    x = re.fullmatch(r"(\w+?)K\d+(?:_m\d+|G)", module)
    return x.group(1) + "/K" if x else None


def read_xz(name):
    with lzma.open(os.path.join(DATA, name), "rt", encoding="utf-8", newline="\n") as f:
        return f.read()


def work(job):
    """job = (number of a table or None for the single texts, wanted modules or None for all); returned: rows (module, sum), and the texts are written where they are wanted"""
    table, want, write = job
    rows = []

    def done(name, t):
        b = t.encode("utf-8")
        rows.append((name, hashlib.sha256(b).hexdigest()))
        if write:
            p = os.path.join(OUT, name.replace(".", "/") + ".lean")
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "wb") as o:
                o.write(b)

    if table is None:
        for x in read_xz("single_texts.xz").split("\x05"):
            if x:
                name, t = x.split("\n", 1)
                if want is None or name in want:
                    done(name, t)
        return rows
    for name, lines in cells_of(read_xz("trees_%03d.xz" % table)):
        if want is None or name in want:
            c = Cell(name, lines, FORMS)
            for i, x in enumerate(c.node):
                if x[1] is not None and (want is None or x[0] in want[name]):
                    done(x[0], c.text(i))
    return rows


def begin(data, out):
    global DATA, OUT, FORMS
    DATA, OUT = data, out
    FORMS = json.load(open(os.path.join(DATA, "forms.json"), encoding="utf-8"))


def main():
    what = sys.argv[3]
    begin(sys.argv[1], sys.argv[2])
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    index = {}
    for l in open(os.path.join(DATA, "index.tsv")):
        a = l.rstrip("\n").split("\t")
        index[a[0]] = int(a[1])
    write, missing = not what.startswith("check"), 0
    if what in ("all", "check"):
        jobs = [(t, None, write) for t in sorted(set(index.values()))] + [(None, None, write)]
        asked = None
    else:
        asked = [what] if what[0] != "@" and not what.startswith("check@") else open(what.split("@", 1)[1]).read().split()
        J = {}
        for m in asked:
            c = cell_of(m)
            if c in index:
                J.setdefault(index[c], {}).setdefault(c, set()).add(m)
            else:
                J.setdefault(None, set()).add(m)
        jobs = [(t, w, write) for t, w in J.items()]
    sums = {}
    for l in read_xz("new_sums.tsv.xz").split("\n") if os.path.exists(os.path.join(DATA, "new_sums.tsv.xz")) else []:
        a = l.split("\t")
        if len(a) == 3 and (asked is None or len(asked) > 1000 or a[0] in asked):
            sums[a[0]] = a[2]
    os.makedirs(OUT, exist_ok=True)
    good = bad = 0
    seen = set()
    with multiprocessing.Pool(lanes, begin, (DATA, OUT)) as p, open(os.path.join(OUT, "made_sums.tsv"), "w") as o:
        for rows in p.imap_unordered(work, jobs, 1):
            for m, s in rows:
                o.write("%s\t%s\n" % (m, s))
                seen.add(m)
                if sums.get(m) == s:
                    good += 1
                else:
                    bad += 1
                    print("other sum", m)
            o.flush()
    missing = len(sums) - len(seen) if asked is None else len(set(asked) - seen)
    print("texts right %d, other sum %d, asked for and not in the tables %d" % (good, bad, missing))
    sys.exit(1 if bad or missing else 0)


if __name__ == "__main__":
    main()
