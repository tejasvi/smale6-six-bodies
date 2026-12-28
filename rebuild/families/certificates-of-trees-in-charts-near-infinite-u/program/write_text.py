"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]   or   .. check [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of its box and trees (node_texts.py).
LIST: a file with one module a line; all: every module of the tables;
check: every module is written, but only its SHA-256 is kept (OUT/made_sums.tsv) and compared with DATA/new_sums.tsv.xz.
"""
import bisect
import hashlib
import json
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import node_texts

CERTIFICATE = re.compile(r".*_m\d+")


class Tables:
    def __init__(self, data):
        self.data = data
        self.forms = json.loads(lzma.open(os.path.join(data, "forms.xz")).read())
        self.index = [l.rstrip("\n").split("\t") for l in open(os.path.join(data, "index.tsv"))]
        self.first = [r[1] for r in self.index]
        self.joined = {}
        for l in lzma.open(os.path.join(data, "joined.xz"), "rt"):
            a = l.rstrip("\n").split("\t")
            self.joined[a[0]] = a[1:]

    def certificates(self, n):
        for l in lzma.open(os.path.join(self.data, self.index[n][0]), "rt"):
            yield l.rstrip("\n").split("\t")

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


def write(job):
    kind, row = job
    f = TABLES.forms
    if kind == "m":                    # name; form; box; digits of the top tree; digits of the trees of the parts
        name = row[0]
        t = node_texts.certificate(f["m"][int(row[1]) - 1], name, [int(x) for x in row[2].split()], row[3], row[4].split(" "))
    elif kind == "j":                  # name; forms of the file, of the part for each M, of the last step; the M, each with the number of its checks; box; digits of the small tree
        name = row[0]
        j, p, o = (int(x) - 1 for x in row[1].split())
        u = row[2].split(" ")
        t = node_texts.joined(f["j"][j].replace("{{cell}}", name[:-3]), f["p"][p], f["o"][o], name, [(u[i], int(u[i + 1])) for i in range(0, len(u), 2)], [int(x) for x in row[3].split()], row[4])
    else:
        name, t = row
    t = t.encode("utf-8")
    if SUMS:
        return name, hashlib.sha256(t).hexdigest()
    with open(os.path.join(OUT, name + ".lean"), "wb") as g:
        g.write(t)
    return name, ""


def jobs(names):
    if names is None:
        for n in range(len(TABLES.index)):
            for row in TABLES.certificates(n):
                yield "m", row
        for name, row in TABLES.joined.items():
            yield "j", [name] + row
        for row in TABLES.singles():
            yield "s", row
        return
    m = {x for x in names if CERTIFICATE.fullmatch(x)}
    for n in sorted({bisect.bisect_right(TABLES.first, x) - 1 for x in m}):
        for row in TABLES.certificates(n) if n >= 0 else ():
            if row[0] in m:
                yield "m", row
    rest = names - m
    for x in sorted(rest & set(TABLES.joined)):
        yield "j", [x] + TABLES.joined[x]
    rest -= set(TABLES.joined)
    if rest:
        for row in TABLES.singles():
            if row[0] in rest:
                yield "s", row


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
    for name, s in pool.imap_unordered(write, jobs(left if left is None else set(left)), 4) if pool else map(write, jobs(left if left is None else set(left))):
        count += 1
        if sums:
            sums.write("%s\t%s\n" % (name, s))
        if left is not None:
            left.discard(name)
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
