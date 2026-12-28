"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]   or   .. check [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of its trees (forest_texts.py).
LIST: a file with one module a line; all: every module of the tables;
check: every module is written, but only its SHA-256 is kept (OUT/made_sums.tsv) and compared with DATA/new_sums.tsv.xz.
"""
import bisect
import collections
import hashlib
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forest_texts

END = re.compile(r"(Glue|P\d+)$")


class Tables:
    def __init__(self, data):
        self.data = data
        forms = {}

        def form(kind, n):
            if n == "0":
                return None
            if (kind, n) not in forms:
                forms[kind, n] = open(os.path.join(data, "forms", "%s-%03d.txt" % (kind, int(n))), encoding="utf-8").read()
            return forms[kind, n]

        self.styles = {}
        for l in open(os.path.join(data, "styles.tsv")):
            if l[0] != "#":
                s, a, b, c, most, room, step, roots, qc, wide, grouped, deal, way, block = l.split()
                self.styles[s] = (form("numbers", a), form("checks", b), form("statement", c), int(most), int(room), int(step), int(roots), int(qc), int(wide), int(grouped), deal, way, int(block))
        self.form = form
        self.index = [l.rstrip("\n").split("\t") for l in open(os.path.join(data, "index.tsv"))]
        self.first = [r[1] for r in self.index]
        self.others = dict(l.rstrip("\n").split("\t") for l in open(os.path.join(data, "others.tsv")))          # names that stand in no table of trees

    def batches(self):
        """name; form; form of a part; line ends between two parts; the modules X, each with the portions of its checks"""
        for l in lzma.open(os.path.join(self.data, "batches.xz"), "rt", encoding="utf-8"):
            name, form, part, between, units = l.rstrip("\n").split("\t")
            yield name, self.form("batch", form), self.form("part", part), int(between), [(u.split(" ")[0], [int(c) for c in u.split(" ")[1:]]) for u in units.split("|")]

    def singles(self):
        """texts that stand in a table as they are: first a line with their number, then name and length of each, then the texts"""
        t = lzma.open(os.path.join(self.data, "single_texts.xz")).read()
        a = t.index(b"\n") + 1
        rows = []
        for _ in range(int(t[:a])):
            b = t.index(b"\n", a)
            rows.append(t[a:b].decode().split("\t"))
            a = b + 1
        for name, n in rows:
            yield name, t[a:a + int(n)].decode()
            a += int(n)

    def rows(self, n, wanted=None):
        """name; style; number of files XP..; 1 with XGlue; numbers of the boxes (-: all of them); boxes (with the open labels behind, where they are not 255); number of digits of each tree"""
        t = lzma.open(os.path.join(self.data, self.index[n][0])).read().decode()
        a = t.index("\n") + 1
        rows = []
        for _ in range(int(t[:a])):
            b = t.index("\n", a)
            rows.append(t[a:b].split("\t"))
            a = b + 1
        for name, style, pieces, glue, index, boxes, lengths in rows:
            lengths = [int(x) for x in lengths.split()]
            if wanted is None or name in wanted:
                roots, e = [], a
                for b, m in zip(boxes.split("|"), lengths):
                    b = [int(x) for x in b.split()]
                    roots.append((tuple(b[:10]), b[10] if len(b) > 10 else 255, t[e:e + m]))
                    e += m
                yield name, ["P%d" % i for i in range(int(pieces))] + ["Glue"] * int(glue), self.styles[style], roots, int(pieces), None if index == "-" else [int(x) for x in index.split()]
            a += sum(lengths)


def write(job):
    if len(job) == 2:                  # a text as it is
        name, text = job
        texts = [("", text)]
    elif len(job) == 5:                # a file with the last part of many modules
        name = job[0]
        texts = [("", forest_texts.batch(*job))]
    else:
        name, ends, style, roots, pieces, index = job
        x = forest_texts.Forest(name, style, roots, pieces, index)
        texts = ((end, x.text(end)) for end in ends)
    done = []
    for end, t in texts:
        t = t.encode("utf-8")
        if SUMS:
            done.append((name + end, hashlib.sha256(t).hexdigest()))
        else:
            with open(os.path.join(OUT, name + end + ".lean"), "wb") as f:
                f.write(t)
            done.append((name + end, ""))
    return done


def jobs(names):
    if names is None:
        for n in range(len(TABLES.index)):
            for name, ends, *rest in TABLES.rows(n):
                yield (name, [""] + ends, *rest)
        yield from TABLES.batches()
        yield from TABLES.singles()
        return
    many, single = ({m for m in names if TABLES.others.get(m) == k} for k in ("batches", "single_texts"))
    if many:
        yield from (b for b in TABLES.batches() if b[0] in many)
    if single:
        yield from (b for b in TABLES.singles() if b[0] in single)
    w = collections.defaultdict(lambda: collections.defaultdict(list))
    for m in sorted(names - many - single):
        q = END.search(m)
        name, end = (m[:q.start()], q.group(1)) if q else (m, "")
        w[bisect.bisect_right(TABLES.first, name) - 1][name].append(end)
    for n in sorted(w):
        for name, ends, *rest in TABLES.rows(n, w[n]) if n >= 0 else ():
            yield (name, [e for e in w[n][name] if e in ends or not e], *rest)


def main():
    global TABLES, OUT, SUMS
    data, OUT, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    SUMS = os.path.join(OUT, "made_sums.tsv") if names[0] == "check" else None
    TABLES = Tables(data)
    lanes = 1
    if names[0] in ("all", "check") or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        names = None if names[0] in ("all", "check") else [l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()]
    os.makedirs(OUT, exist_ok=True)
    left = None if names is None else set(names)
    sums = open(SUMS, "w") if SUMS else None
    count = 0
    pool = multiprocessing.get_context("fork").Pool(lanes) if lanes > 1 else None
    for done in pool.imap_unordered(write, jobs(left), 2) if pool else map(write, jobs(left)):
        count += len(done)
        if sums:
            sums.write("".join(["%s\t%s\n" % d for d in done]))
        if left is not None:
            left -= {m for m, _ in done}
    if left:
        raise SystemExit("%d modules do not stand in the tables, such as %s" % (len(left), min(left)))
    print("%d texts written" % count)
    if SUMS:
        sums.close()
        listed = {l.split("\t")[0]: l.rstrip("\n").split("\t")[2] for l in lzma.open(os.path.join(data, "new_sums.tsv.xz"), "rt")}
        made = dict(l.rstrip("\n").split("\t") for l in open(SUMS))
        right = sum(listed.get(m) == s for m, s in made.items())
        print("sums right %d, other %d, not written %d" % (right, len(made) - right, len(set(listed) - set(made))))
        sys.exit(right != len(listed) or right != count)


if __name__ == "__main__":
    main()
