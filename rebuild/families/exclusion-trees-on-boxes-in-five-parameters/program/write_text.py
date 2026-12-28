"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of its tree (module_texts.py).
LIST: a file with one module a line; all: every module of the tables.
"""
import bisect
import collections
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import module_texts

END = re.compile(r"(K\d+|J[A-Z]*\d+x\d+_\d+|Glue|Pil)$")


class Tables:
    def __init__(self, data):
        self.data = data
        forms = {None: None}

        def form(kind, n=None):
            name = kind + ".txt" if n is None else "%s-%02d.txt" % (kind, int(n)) if n != "0" else None
            if name not in forms:
                forms[name] = open(os.path.join(os.environ.get("FORMS", os.path.join(data, "forms")), name), encoding="utf-8").read()
            return forms[name]

        self.styles = {}
        for l in open(os.path.join(data, "styles.tsv")):
            if l[0] != "#":
                s, a, b, c, most, step, qc = l.split()
                self.styles[s] = (form("numbers", a), form("statement", b), form("last", c), form("checks"), form("checks-again"), int(most), int(step), int(qc))
        self.index = [l.rstrip("\n").split("\t") for l in open(os.path.join(data, "index.tsv"))]
        self.first = [r[1] for r in self.index]
        self.again = {}
        for l in lzma.open(os.path.join(data, "dealt-again.tsv.xz"), "rt"):
            name, row = l.rstrip("\n").split("\t")
            self.again[name] = [(p, d, int(n)) for p, d, n in (x.split(":") for x in row.split(" "))]
        self.other = {}
        for l in open(os.path.join(data, "other-editions.tsv")):
            if l[0] != "#":
                name, portions, step, opens = l.rstrip("\n").split("\t")
                self.other[name] = int(portions), int(step), {p: self.styles[s][p == "Glue"] for p, s in (x.split(":") for x in opens.split())}

    def portion(self, n):
        """the trees of a table: name, style, number of files with checks, further files (1: XGlue, 2: XPil, 3: both), open labels, box, number of digits; then all digits in one row"""
        t = lzma.open(os.path.join(self.data, self.index[n][0])).read().decode()
        a = t.index("\n") + 1
        for _ in range(int(t[:a])):
            b = t.index("\n", a)
            yield t[a:b].split("\t"), None
            a = b + 1
        yield None, t[a:]

    def trees(self, n, wanted=None):
        rows, digits = [], ""
        for row, rest in self.portion(n):
            if row:
                rows.append(row)
            else:
                digits = rest
        at = 0
        for name, style, files, further, labels, box, length in rows:
            e = at + int(length)
            if wanted is None or name in wanted:
                yield module_texts.Tree(name, self.styles[style], int(files), int(labels), tuple(map(int, box.split())), digits[at:e], self.again.get(name, ()), self.other.get(name)), int(further)
            at = e

    def place(self, module):
        """portion, name of the tree, end of the module's name"""
        m = END.search(module)
        name, end = (module[:m.start()], m.group(1)) if m else (module, "")
        return bisect.bisect_right(self.first, name) - 1, name, end


def ends_of(tree, further):
    return [""] + tree.files_of_checks() * (tree.files > 0) + ["Glue"] * (further & 1) + ["Pil"] * (further >> 1)


def one(job):
    out, n, wanted = job
    done = 0
    for tree, further in TABLES.trees(n, wanted):
        for end in (ends_of(tree, further) if wanted is None else wanted[tree.name]):
            with open(os.path.join(out, tree.name + end + ".lean"), "w", encoding="utf-8") as f:
                f.write(tree.text(end))
            done += 1
    return done


def main():
    global TABLES
    data, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    TABLES = Tables(data)
    lanes = 1
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        names = None if names[0] == "all" else [l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()]
    if names is None:
        jobs = [(out, n, None) for n in range(len(TABLES.index))]
    else:
        ask = collections.defaultdict(lambda: collections.defaultdict(list))
        for m in names:
            n, tree, end = TABLES.place(m)
            ask[n][tree].append(end)
        jobs = [(out, n, dict(w)) for n, w in sorted(ask.items())]
    os.makedirs(out, exist_ok=True)
    if lanes > 1 and len(jobs) > 1:
        with multiprocessing.get_context("fork").Pool(min(lanes, len(jobs))) as pool:
            done = sum(pool.imap_unordered(one, jobs))
    else:
        done = sum(map(one, jobs))
    if names is not None and done != len(names):
        raise SystemExit("%d of %d modules stand in the tables" % (done, len(names)))
    print("%d texts written" % done)


if __name__ == "__main__":
    main()
