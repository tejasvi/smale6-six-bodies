"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]   or   .. check [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of its trees and checks (zoom_texts.py).
LIST: a file with one module a line; all: every module of the tables;
check: every module is written, but only its SHA-256 is kept (OUT/made_sums.tsv) and compared with DATA/new_sums.tsv.xz.
"""
import collections
import hashlib
import json
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zoom_texts

NAME = re.compile(r"(GSC1Z.+?)(K\d+|EqP\d+|Eq|Final|Glue)?")
KINDS = "xkgeaf"       # X, XK.., XGlue, XEqP.., XEq, XFinal


class Tables:
    def __init__(self, data):
        self.data = data
        self.forms = json.loads(lzma.open(os.path.join(data, "forms.xz")).read())
        self.index = [l.rstrip("\n").split("\t") for l in open(os.path.join(data, "index.tsv"))]
        self.rows = {}
        for l in lzma.open(os.path.join(data, "checks.xz"), "rt"):
            a = l.rstrip("\n").split("\t")
            self.rows[a[0]] = a[1:]
        t = lzma.open(os.path.join(data, "single_texts.xz")).read()
        a = t.index(b"\n") + 1
        rows = []
        for _ in range(int(t[:a])):
            b = t.index(b"\n", a)
            rows.append(t[a:b].decode().split("\t"))
            a = b + 1
        self.single = {}
        for name, n in rows:
            self.single[name] = t[a:a + int(n)].decode()
            a += int(n)

    def ends(self, name):
        """what the names of the files of X end in"""
        own = dict(zip(KINDS, self.rows[name][0].split()))
        boxes, files = int(self.rows[name][1]), int(self.rows[name][2])
        out = [""] * (own["x"] != "0")
        if own["k"] != "0":
            out += ["K%d" % p for p in range(files)]
        out += ["Glue"] * (own["g"] != "0")
        if own["e"] != "0":
            out += ["EqP%d" % p for p in range((boxes - 1) // zoom_texts.PART + 1)]
        return out + ["Eq"] * (own["a"] != "0" or name + "Eq" in self.single) + ["Final"] * (own["f"] != "0")

    def trees(self, name):
        """box and digits of every tree of X"""
        table = [r[0] for r in self.index if r[1] <= name][-1]
        t = lzma.open(os.path.join(self.data, table)).read().decode()
        a = t.index("\n") + 1
        rows = []
        for _ in range(int(t[:a])):
            b = t.index("\n", a)
            rows.append(t[a:b].split("\t"))
            a = b + 1
        for x, boxes, lengths in rows:
            lengths = [int(n) for n in lengths.split()]
            if x == name:
                out = []
                for b, n in zip(boxes.split("|"), lengths):
                    out.append((tuple(int(y) for y in b.split()), t[a:a + n]))
                    a += n
                return out
            a += sum(lengths)
        raise SystemExit("no trees of " + name)


def write(job):
    name, ends = job
    forms, boxes, files, target, most, room, row = TABLES.rows[name]
    form = {k: TABLES.forms[k][int(n) - 1] if n != "0" else None for k, n in zip(KINDS, forms.split())}
    row = [int(c) for c in row.split()] if row != "-" else [1]
    z = zoom_texts.Zoom(name, row, int(boxes), int(files), target)
    done = []
    for end in ends:
        if name + end in TABLES.single:
            t = TABLES.single[name + end]
        elif end == "":
            roots = TABLES.trees(name)
            portions, tops = zoom_texts.forest(roots, int(most))
            if zoom_texts.counts(portions, int(room)) != row:
                raise SystemExit("the checks of %s do not follow from its trees" % name)
            t = zoom_texts.fill(form["x"], dict(z.values(), numbers=zoom_texts.numbers(portions, tops, roots)))
        elif end == "Glue":
            t = z.glue(form["g"])
        elif end == "Eq":
            t = z.all_equal(form["a"])
        elif end == "Final":
            t = zoom_texts.fill(form["f"], z.values())
        elif end[0] == "K":
            t = z.part(form["k"], int(end[1:]))
        else:
            t = z.equal(form["e"], int(end[3:]))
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
        w = {x: TABLES.ends(x) for x in TABLES.rows}
    else:
        w = collections.defaultdict(list)
        for m in sorted(names):
            q = NAME.fullmatch(m)
            if q and q.group(1) in TABLES.rows and (q.group(2) or "") in TABLES.ends(q.group(1)):
                w[q.group(1)].append(q.group(2) or "")
    for x, ends in w.items():
        for a in range(0, len(ends), 200):
            yield x, ends[a:a + 200]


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
    for done in pool.imap_unordered(write, jobs(left)) if pool else map(write, jobs(left)):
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
