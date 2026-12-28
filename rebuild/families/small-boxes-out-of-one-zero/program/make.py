#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module to OUT/<its path>.lean
make.py --all OUT [LANES]    writes the texts of all modules, LANES blocks side by side
make.py --names              prints the names of all modules

The numbers of a small box are made again out of what the table keeps of it (see boxes.py): a polynomial and an inverse, computed in floating
point. Every step of that is written out (steps.py), so all machines give the same digits. What still differs is added from a list of corrections."""
import lzma
import os
import sys
from itertools import accumulate, islice

import boxes
import root
import store


def index():
    with lzma.open(os.path.join(store.DATA, "index.xz"), "rt", encoding="utf-8") as f:
        return [line.rstrip("\n").split("\t") for line in f]


def save(name, text, out):
    p = os.path.join(out, *name.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = "%s.%d" % (p, os.getpid())                               # several calls may write into one folder at once: a file appears whole
    with open(q, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(q, p)


def signed(v):
    return v >> 1 if not v & 1 else -((v + 1) >> 1)


def whole(row):
    """pairs of halves of 64 bits -> whole numbers"""
    return [lo | hi << 64 for lo, hi in zip(row[::2], row[1::2])]


def scaled(row):
    return [int(v * boxes.SC) for v in row]


def folds(B, names, frames, only):
    W, numbers, long = B.head["long"], B.rows("numbers"), B.rows("long")
    for n, t, c in zip(names, frames, B.column("boxes")):
        T, L = list(islice(numbers, c)), list(islice(long, c))
        if only is None or n in only:
            T = [scaled(r) for r in T]
            for f, w in zip(T, L):
                for j, v in zip(W, whole(w)):
                    f[j] = signed(v)
            yield n, t, T, "packed", ""


def small_boxes(B, names, frames, only):
    kinds, box, zero, flags, radii, scales = [B.head["kinds"][k] for k in B.column("kind")], *(list(B.rows(x)) for x in ("box", "zero", "flags", "radii", "scales"))
    add, fixes = {}, zip(B.column("add_place"), B.rows("add_value"))
    for i, n in B.rows("add_box"):
        add[i] = [(j, signed(a | b << 32 | c << 64 | d << 96)) for j, (a, b, c, d) in islice(fixes, n)]
    ref, near, U = B.column("ref"), list(B.rows("near")), 2.0 ** 80
    own = list(accumulate(f[3] & 1 for f in flags))              # boxes with scales of their own; the others have the size of the zero
    led = list(accumulate(f[3] & 12 > 0 for f in flags))         # boxes whose zero is found again from an earlier box of the same file ..
    kept = list(accumulate(f[3] >> 2 & 1 for f in flags))        # .. and has to be right to the last digit
    at = 0
    for n, t, c, (way, count, chart, loops, first, skeleton) in zip(names, frames, B.column("boxes"), kinds):
        if only is None or n in only:
            T, Z, equations = [], [], root.system(count, first, chart)
            for i, signs in enumerate(boxes.signs(t, first), at):
                if flags[i][3] & 8:                              # the zero of the earlier box is near enough: leaf_wall.py finds its own
                    z = Z[-ref[led[i] - 1]]
                elif flags[i][3] & 4:
                    y = Z[-ref[led[i] - 1]]
                    g = root.again(equations, [complex(y[2 * j], y[2 * j + 1]) for j in range(7)], box[i][0], box[i][2])
                    z = [(int(round(v * U)) + signed(d)) / U for v, d in zip(g, near[kept[i] - 1])]
                else:
                    z = list(zero[i - led[i]])
                    if flags[i][3] & 2:                          # the zero is its own mirror image
                        z[6:8], z[10:12] = [z[4], -z[5]], [z[8], -z[9]]
                Z.append(z)
                way_of_box = "h" if flags[i][3] & 16 else loops
                f = boxes.made(count, signs, chart, [complex(z[2 * j], z[2 * j + 1]) for j in range(7)], scaled(box[i]), flags[i][:3], *whole(radii[i]),
                               scaled(scales[own[i] - 1] if flags[i][3] & 1 else boxes.sizes(z, chart)), way_of_box)
                if way_of_box == "h":
                    Z[-1] = [v / U for j in range(7) for v in f[4 + 21 * j:6 + 21 * j]]
                for j, v in add.get(i, ()):
                    f[j] += v
                T.append(f)
            yield n, t, T, way, skeleton
        at += c


def files(name, only=None):
    """the files of a block (only those in the set `only`, if there is one): name, frame, numbers of its small boxes, way, skeleton"""
    B = store.Block(name)
    names, frames = B.files()
    if B.head["way"] == "text":
        return ((n, t, [], None, "") for n, t in zip(names, frames) if only is None or n in only)
    return (folds if B.head["way"] == "fold" else small_boxes)(B, names, frames, only)


def block(job):
    """writes the texts of a block (or the one named by only)"""
    name, out, only = job
    for n, frame, T, way, skeleton in files(name, only and {only}):
        save(n, boxes.join(frame, T, way, skeleton), out)


def main():
    a = sys.argv[1:]
    if a[:1] == ["--names"]:
        print("\n".join(n for n, _ in index()))
    elif a[:1] == ["--all"] and len(a) > 1:
        from multiprocessing import Pool
        size = lambda b: -os.path.getsize(os.path.join(store.DATA, "blocks", b + ".zip"))
        with Pool(int(a[2]) if len(a) > 2 else 1) as pool:
            for _ in pool.imap_unordered(block, [(b, a[1], None) for b in sorted({b for _, b in index()}, key=size)]):
                pass
    elif len(a) == 2:
        b = dict(index()).get(a[0])
        if b is None:
            sys.exit("no module %s in this folder" % a[0])
        block((b, a[1], a[0]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
