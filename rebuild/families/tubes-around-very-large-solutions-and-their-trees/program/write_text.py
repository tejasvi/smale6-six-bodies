"""write_text.py DATA NUMBERS OUT MODULE   or   write_text.py DATA NUMBERS OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean and holds it against its SHA-256.
A file `<part>.C<n>` is computed: NUMBERS (numbers.c) follows the solution of the part from its start to the centre of the region and along the tree to the boxes of the file, and
certificate_text.py puts the text together. All other files stand as they are in DATA/texts.
LIST: a file with one module a line. OUT = - : nothing is written, the texts are only tested.
"""
import collections
import hashlib
import lzma
import multiprocessing
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certificate_text as T

PER = 24                                             # certificates in a file


def numbering(word):
    """the plain word (0 1 2 c .) and the numbers of the boxes. A halved box gives the next two numbers to its halves when it is taken from the stack, and the second half is
    taken first. A box marked A B C in place of 0 1 2 was halved at once, because its centre was not reached: its halves got their numbers together with the box itself.
    Returned: for every box in the order of a plain stack the number that the search gave it (None = the same)."""
    if not any(c in "ABC" for c in word):
        return word, None
    box, at = [], 0

    def read():
        nonlocal at
        c, k = word[at], len(box)
        box.append([c, None, None])
        at += 1
        if c in "012ABC":
            box[k][2] = read()
            box[k][1] = read()
        return k

    read()
    given, plain, free, count, stack = {0: 0}, {0: 0}, 1, 1, [0]

    def give(k):
        nonlocal free
        a, b = box[k][1], box[k][2]
        given[a], given[b] = free, free + 1
        free += 2
        for q in (a, b):
            if box[q][0] in "ABC":
                give(q)

    if box[0][0] in "ABC":
        give(0)
    while stack:
        k = stack.pop()
        c, a, b = box[k]
        if a is None:
            continue
        if c in "012":
            give(k)
        plain[a], plain[b] = count, count + 1
        count += 2
        stack += [a, b]
    return "".join("012"["ABC".index(c)] if c in "ABC" else c for c in word), {plain[k]: given[k] for k in plain}


def certified(word):
    """the numbers of the boxes with a certificate, in the order of a plain stack"""
    out, stack, free = [], [0], 1
    for c in word:
        i = stack.pop()
        if c in "012":
            stack += [free, free + 1]
            free += 2
        elif c == "c":
            out.append(i)
    return sorted(out)


def part_of(data, name):
    with open(os.path.join(data, "parts.tsv")) as f:
        for line in f:
            if line.startswith(name + "\t"):
                _, kind, chart, start, word = line.rstrip("\n").split("\t")
                return kind, [int(x) for x in chart.split()], start, word
    raise SystemExit("no such part: " + name)


def computed(data, numbers, part, files):
    """the texts of the files <part>.C<n>, n in files"""
    kind, chart, start, word = part_of(data, part)
    exponents, rho, root = chart[:9], chart[9:12], chart[12:18]
    plain, given = numbering(word)
    number = (lambda i: i) if given is None else given.get
    place = {number(i): i for i in certified(plain)}
    all_boxes = sorted(place)
    want = {n: all_boxes[PER * n:PER * n + PER] for n in files}
    radii = {}
    with lzma.open(os.path.join(data, "radii", part + ".xz"), "rt") as f:
        for i, line in zip(all_boxes, f):
            radii[i] = [int(x) for x in line.split()]
    ids = sorted(place[i] for v in want.values() for i in v)
    unit = lambda v: " ".join(repr(x / 2 ** 64) for x in v)
    ask = "%s %s %s %s %s 256\n%s\n0\n%d %s\n0\n" % (kind, " ".join(map(str, exponents)), unit(rho), unit(root), start, plain, len(ids), " ".join(map(str, ids)))
    p = subprocess.run([numbers], input=ask.encode(), stdout=subprocess.PIPE)
    if p.returncode:
        raise SystemExit("the number program failed for " + part)
    found = {}
    for head, d in T.records(p.stdout):
        i = number(head[0])
        found[i] = T.certificate(head, d, exponents, rho, radii[i])
    return {"MWBT013.%s.C%04d" % (part, n): T.text(part, n, [(i, found[i]) for i in want[n]]) for n in files}


def stored(data, group, names):
    """texts that stand as they are: DATA/texts/<group>.xz, each behind a line with the mark 1E and its name"""
    out = {}
    with lzma.open(os.path.join(data, "texts", group + ".xz"), "rb") as f:
        for piece in f.read().split(b"\x1e")[1:]:
            name, text = piece.split(b"\n", 1)
            if name.decode() in names:
                out[name.decode()] = text
    return out


def work(job):
    data, numbers, out, group, names, sums, how = job
    if how == "C":
        got = computed(data, numbers, group, [int(n.rsplit(".C", 1)[1]) for n in names])
    else:
        got = stored(data, group, set(names))
    for name in names:
        text = got.get(name)
        if text is None or hashlib.sha256(text).hexdigest() != sums[name]:
            return "NOT THE PUBLISHED TEXT: " + name, 0
        if out != "-":
            path = os.path.join(out, *name.split(".")) + ".lean"
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open("%s.%d" % (path, os.getpid()), "wb") as f:
                f.write(text)
            os.replace("%s.%d" % (path, os.getpid()), path)
    return "", len(names)


def main():
    data, numbers, out, what = sys.argv[1:5]
    lanes = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    wanted = None if what == "all" else {l.split("\t")[0].strip() for l in open(what[1:]) if l.strip()} if what.startswith("@") else {what}
    sums, groups = {}, collections.defaultdict(list)
    with lzma.open(os.path.join(data, "sums.tsv.xz"), "rt") as f:
        for line in f:
            name, total = line.rstrip("\n").split("\t")
            if wanted is None or name in wanted:
                sums[name] = total
                m = re.fullmatch(r"MWBT013\.(\w+)\.C\d{4}", name)
                groups[(m.group(1), "C") if m else (name.split(".")[1], "T")].append(name)
    if wanted is not None and len(sums) != len(wanted):
        raise SystemExit("no such module: " + sorted(wanted - set(sums))[0])
    jobs = [(data, numbers, out, g, names[i:i + n], {k: sums[k] for k in names[i:i + n]}, how) for (g, how), names in sorted(groups.items()) for n in [4 if how == "C" else len(names)] for i in range(0, len(names), n)]
    done, bad = 0, 0
    if lanes > 1 and len(jobs) > 1:
        with multiprocessing.get_context("fork").Pool(lanes) as pool:
            for word, n in pool.imap_unordered(work, jobs):
                done, bad = done + n, bad + bool(word)
                if word:
                    print(word, flush=True)
    else:
        for word, n in map(work, jobs):
            done, bad = done + n, bad + bool(word)
            if word:
                print(word, flush=True)
    print("%d texts %s, every one with its published sum" % (done, "tested" if out == "-" else "written"))
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
