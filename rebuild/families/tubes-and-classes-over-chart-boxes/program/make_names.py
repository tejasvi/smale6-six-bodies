#!/usr/bin/env python3
"""Writes the Lean texts of the modules in a file of names (one name a line), as make_text.py writes them.

    make_names.py NAMES OUT [LANES]

The index is read once. The numbers of a piece stand one text behind the other in one stream; so a piece of which many texts are wanted is made in one go
up to the last wanted one, and only the wanted ones are written; are only a few wanted, each is made by itself.
End code 1 when a name is not here; all others are written.
"""
import os
import sys
from multiprocessing import get_context

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import make_text as T  # noqa: E402

READ = 0.15  # reading over the numbers of a text, as a part of the time for making it


def block(job):
    """the wanted texts of one piece; r = the lines of the index for this piece up to the last wanted text, in order"""
    out, want, r = job
    one = [x for x in r if x[0] in want]
    whole = [x[4] for x in r] == list(range(len(r)))  # an index in which texts of the piece are missing: only one by one
    if not whole or sum(1 + READ * x[4] for x in one) < len(r):
        for m, g, i, p, k in one:
            f = T.frame(g, i)
            T.write(out, m, T.fill(f, T.numbers(p, T.class_lines(m, f), k)))
        return len(one)
    f = [T.frame(x[1], x[2]) for x in r]
    a = T.numbers(r[0][3], "".join(T.class_lines(x[0], y) for x, y in zip(r, f)), "all")
    at = 0
    for x, y in zip(r, f):
        n = T.count(y)
        if x[0] in want:
            T.write(out, x[0], T.fill(y, a[at:at + n]))
        at += n
    if at != len(a):
        raise T.Fault("piece %d: %d numbers left over" % (r[0][3], len(a) - at))
    return len(one)


def main(names, out, lanes=1):
    T.look_for_tables()
    with open(names, encoding="utf-8") as fh:
        want = {x.split("\t")[0].strip() for x in fh} - {""}
    by, last = {}, {}
    for x in T.rows():
        by.setdefault(x[3], []).append(x)
        if x[0] in want:
            last[x[3]] = max(x[4], last.get(x[3], 0))
    jobs, here = [], set()
    for p in sorted(last):
        r = sorted((x for x in by[p] if x[4] <= last[p]), key=lambda x: x[4])
        w = {x[0] for x in r} & want
        here |= w
        jobs.append((out, w, r))
    del by
    jobs.sort(key=lambda x: -len(x[2]))
    done = 0
    if lanes > 1 and len(jobs) > 1:
        with get_context("fork").Pool(min(lanes, len(jobs))) as pool:
            for n in pool.imap_unordered(block, jobs):
                done += n
    else:
        for j in jobs:
            done += block(j)
    print("texts written: %d of %d" % (done, len(want)))
    if want - here:
        raise T.Fault("%d names are not in this folder, for instance %s" % (len(want - here), " ".join(sorted(want - here)[:3])))


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    try:
        main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    except T.Fault as e:
        sys.exit(str(e))
