"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of its trees (forest_texts.py).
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
import forest_texts

END = re.compile(r"(Glue|P\d{3}|D)$")


class Tables:
    def __init__(self, data):
        self.data = data
        forms = {}
        folder = os.environ.get("FORMS", os.path.join(data, "forms"))

        def form(kind, n):
            if n == "0":
                return None
            if (kind, n) not in forms:
                forms[kind, n] = open(os.path.join(folder, "%s-%03d.txt" % (kind, int(n))), encoding="utf-8").read()
            return forms[kind, n]

        self.styles = {}
        for l in open(os.path.join(data, "styles.tsv")):
            if l[0] != "#":
                s, a, b, c, *numbers = l.split()
                self.styles[s] = (form("numbers", a), form("statement", b), form("checks", c)) + tuple(map(int, numbers))
        self.form = form
        self.index = {"trees": [], "groups": [], "batches": []}
        for l in open(os.path.join(data, "index.tsv")):
            r = l.rstrip("\n").split("\t")
            self.index[r[0].split("-")[0]].append(r)
        self.first = {k: [r[1] for r in v] for k, v in self.index.items()}

    def rows(self, table):
        t = lzma.open(os.path.join(self.data, table)).read().decode()
        a = t.index("\n") + 1
        r = []
        for _ in range(int(t[:a])):
            b = t.index("\n", a)
            r.append(t[a:b].split("\t"))
            a = b + 1
        return r, t[a:]

    def trees(self, n, wanted=None):
        """name; style; 1 with XGlue; number of files XP..; boxes (with the open labels behind, where they are not 255); number of digits of each tree"""
        rows, digits = self.rows(self.index["trees"][n][0])
        at = 0
        for name, style, glue, pieces, boxes, lengths in rows:
            lengths = [int(x) for x in lengths.split()]
            if wanted is None or name in wanted:
                roots, e = [], at
                for b, m in zip(boxes.split("|"), lengths):
                    b = [int(x) for x in b.split()]
                    roots.append((tuple(b[:10]), b[10] if len(b) > 10 else 255, digits[e:e + m]))
                    e += m
                x = forest_texts.Forest(name, self.styles[style], roots, int(pieces))
                yield name, ["D" if x.pieces else ""] + ["P%03d" % i for i in range(x.pieces)] + ["Glue"] * int(glue), x.text
            at += sum(lengths)

    def groups(self, n, wanted=None):
        """name; form; words that stand behind a member in the proof; box; tree; members (name, number of the tree in it or - for a group, which of the words)"""
        rows, _ = self.rows(self.index["groups"][n][0])
        for name, form, words, box, tree, members in rows:
            if wanted is None or name in wanted:
                m = [x.split(" ") for x in members.split("|")]
                yield name, [""], lambda end: forest_texts.group(name, self.form("group", form), [int(x) for x in box.split()], tree, words.split("|"), [(x, None if i == "-" else int(i), int(w)) for x, i, w in m])

    def batches(self, n, wanted=None):
        """name; form; the modules X (name, number of checks, portions a check, form of its part)"""
        rows, _ = self.rows(self.index["batches"][n][0])
        for name, form, units in rows:
            if wanted is None or name in wanted:
                u = [x.split(" ") for x in units.split("|")]
                yield name, [""], lambda end: forest_texts.batch(name, self.form("batch", form), [(x, int(a), int(b), self.form("part", f)) for x, a, b, f in u])


def one(job):
    out, kind, n, wanted = job
    done = []
    for name, ends, text in getattr(TABLES, kind)(n, wanted):
        for end in (ends if wanted is None else [e for e in ends if e in wanted[name]]):
            with open(os.path.join(out, name + end + ".lean"), "w", encoding="utf-8") as f:
                f.write(text(end))
            done.append(name + end)
    return len(done) if wanted is None else done


def ask(names, kind):
    """the tables in which these modules would stand"""
    w = collections.defaultdict(lambda: collections.defaultdict(set))
    for m in names:
        q = END.search(m) if kind == "trees" else None
        for name, end in {(m, ""), (m[:q.start()], q.group(1)) if q else (m, "")}:
            w[bisect.bisect_right(TABLES.first[kind], name) - 1][name].add(end)
    return [(OUT, kind, n, dict(x)) for n, x in sorted(w.items()) if n >= 0]


def main():
    global TABLES, OUT
    data, OUT, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    TABLES = Tables(data)
    lanes = 1
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        names = None if names[0] == "all" else [l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()]
    os.makedirs(OUT, exist_ok=True)
    pool = multiprocessing.get_context("fork").Pool(lanes) if lanes > 1 else None
    run = pool.imap_unordered if pool else map
    if names is None:
        done = sum(run(one, [(OUT, k, n, None) for k in TABLES.index for n in range(len(TABLES.index[k]))]))
    else:
        left, done = set(names), 0
        for kind in TABLES.index:
            for r in run(one, ask(sorted(left), kind)) if left else ():
                left.difference_update(r)
                done += len(r)
        if left:
            raise SystemExit("%d modules do not stand in the tables, such as %s" % (len(left), min(left)))
    print("%d texts written" % done)


if __name__ == "__main__":
    main()
