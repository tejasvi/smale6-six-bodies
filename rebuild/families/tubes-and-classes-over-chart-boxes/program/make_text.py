#!/usr/bin/env python3
"""Writes the Lean texts of the certified tubes and classes again, byte for byte.

    make_text.py MODULE OUT              one text, at OUT/<its path>.lean
    make_text.py --all OUT [LANES]       all of them, piece by piece
    make_text.py --piece N OUT           the texts of one piece of the number file

A text is put together from its frame (data/frames-*.xz: the text without its packed numbers) and its numbers. The numbers are computed again from
the box, the scales and the root by tube_numbers.cpp in plain double operations of a fixed order; data/numbers-*.gz holds only the differences.
tables:  data/index.tsv.xz    module, group and place of its frame, piece and place of its numbers
         data/groups.tsv      group, file, offset, bytes, texts           (frames, each group one xz stream, frames parted by the byte 0x1e)
         data/pieces.tsv      piece, file, offset, bytes, texts, length   (numbers, each piece one gzip member; its bytes carry seven bits, see seven_bits.py)
The compiled number program is taken from the environment variable TUBE_NUMBERS (make.sh compiles it).
"""
import gzip
import lzma
import os
import subprocess
import sys
import tempfile
from collections import OrderedDict

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, "program"))
from class_lines import class_lines  # noqa: E402
from packed_text import count, fill, integers  # noqa: E402
from seven_bits import from_seven  # noqa: E402

DATA = os.path.join(HERE, "data")
PROGRAM = os.environ.get("TUBE_NUMBERS", os.path.join(HERE, "program", "tube_numbers"))


def table(name):
    t = {}
    with open(os.path.join(DATA, name)) as fh:
        for line in fh:
            f = line.rstrip("\n").split("\t")
            t[int(f[0])] = (f[1],) + tuple(int(x) for x in f[2:])
    return t


GROUPS, PIECES, KEPT = table("groups.tsv"), table("pieces.tsv"), OrderedDict()


class Fault(Exception):
    """a fault that ends the program with one sentence"""


def look_for_tables():
    need = {}
    for t in (GROUPS, PIECES):
        for f in t.values():
            need[f[0]] = max(need.get(f[0], 0), f[1] + f[2])
    for name in sorted(need):
        path = os.path.join(DATA, name)
        if not os.path.exists(path):
            raise Fault("data/%s is not there: it is one of the large tables, DATA.tsv says where they lie" % name)
        if os.path.getsize(path) != need[name]:
            raise Fault("data/%s has %d bytes in place of %d" % (name, os.path.getsize(path), need[name]))


def part(name, at, n):
    with open(os.path.join(DATA, name), "rb") as fh:
        fh.seek(at)
        return fh.read(n)


def frame(g, i):
    if g not in KEPT:
        name, at, n, _ = GROUPS[g]
        KEPT[g] = lzma.decompress(part(name, at, n)).split(b"\x1e")
        if len(KEPT) > 4:
            KEPT.popitem(last=False)
    return KEPT[g][i].decode("utf-8")


def rows(want=None):
    """lines of the index: module, group, place, piece, place; all, or only one module, or only one piece"""
    out = []
    with lzma.open(os.path.join(DATA, "index.tsv.xz"), "rt", encoding="utf-8") as fh:
        for line in fh:
            if isinstance(want, str) and not line.startswith(want + "\t"):
                continue
            m, g, i, p, k = line.rstrip("\n").split("\t")
            if isinstance(want, int) and int(p) != want:
                continue
            out.append((m, int(g), int(i), int(p), int(k)))
    return out


def numbers(piece, lines, which):
    name, at, n, _, size = PIECES[piece]
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "piece"), "wb") as fh:
            fh.write(from_seven(gzip.decompress(part(name, at, n)), size))
        with open(os.path.join(d, "lines"), "w", encoding="utf-8") as fh:
            fh.write(lines)
        r = subprocess.run([PROGRAM, os.path.join(DATA, "systems.txt"), "dec", os.path.join(d, "piece"), "0", str(size), os.path.join(d, "lines"), str(which), "-"],
                           stdout=subprocess.PIPE, check=True)
    return integers(r.stdout)


def write(out, module, text):
    path = os.path.join(out, module.replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    new = "%s.%d" % (path, os.getpid())
    with open(new, "w", encoding="utf-8", newline="") as fh:
        fh.write(text)
    os.replace(new, path)


def one(module, out):
    r = rows(module)
    if not r:
        raise Fault("not in this folder: " + module)
    m, g, i, p, k = r[0]
    f = frame(g, i)
    write(out, m, fill(f, numbers(p, class_lines(m, f), k)))


def piece(p, out, r=None):
    r = sorted(r or rows(p), key=lambda x: x[4])
    f = [frame(x[1], x[2]) for x in r]
    a = numbers(p, "".join(class_lines(x[0], y) for x, y in zip(r, f)), "all")
    at = 0
    for x, y in zip(r, f):
        n = count(y)
        write(out, x[0], fill(y, a[at:at + n]))
        at += n
    if at != len(a):
        raise Fault("piece %d: %d numbers left over" % (p, len(a) - at))
    return len(r)


def work(t):
    return piece(t[0], t[1], t[2])


def main(a):
    look_for_tables()
    if len(a) >= 2 and a[0] == "--all":
        from multiprocessing import get_context
        by, done = {}, 0
        for x in rows():
            by.setdefault(x[3], []).append(x)
        with get_context("fork").Pool(int(a[2]) if len(a) > 2 else os.cpu_count()) as pool:
            for n in pool.imap_unordered(work, [(p, a[1], by[p]) for p in sorted(by)]):
                done += n
        print("texts written: %d" % done)
    elif len(a) == 3 and a[0] == "--piece":
        print("texts written: %d" % piece(int(a[1]), a[2]))
    elif len(a) == 2:
        one(a[0], a[1])
    else:
        raise Fault(__doc__)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        main(sys.argv[1:])
    except Fault as e:
        sys.exit(str(e))
