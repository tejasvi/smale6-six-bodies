#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module to OUT/<module>.lean
make.py --all OUT [LANES]    writes the texts of all modules, LANES groups side by side
make.py --names              prints the names of all modules

The numbers of a certificate are computed again in floating point, on the way down the tree of its cylinder (cylinder.py), and every step of that is
written out (steps.py), so all machines give the same digits. The texts around them come from short recipes (frames.py)."""
import json
import os
import re
import sys
import zipfile

import cylinder
import frames


def cylinders():
    return sorted(f[:-4] for f in os.listdir(cylinder.DATA) if f.endswith(".zip"))


def inside(c):
    """names of the modules of a cylinder inside it: L000, S000, Tree, ...; one of the name "" is the whole cylinder in one file"""
    return list(json.loads(zipfile.ZipFile(os.path.join(cylinder.DATA, c + ".zip")).read("texts.json"))["files"])


def full(c, m):
    return c + "_" + m if m else c


def texts(C, wanted):
    """module and text for the modules `wanted` of a cylinder (names inside it)"""
    patterns, files = C.texts["patterns"], C.texts["files"]
    nodes, known = None, {}

    def trees(t, cut, leaf):
        nonlocal nodes
        if nodes is None:
            nodes = C.places()
        if (t, cut, leaf) not in known:
            known[t, cut, leaf] = frames.tree(nodes, C.first[cylinder.TREES.index(t)], cut, leaf, C.names)[0]
        return known[t, cut, leaf]

    for m in wanted:
        runs = [p for p in files[m] if isinstance(p, list) and isinstance(p[0], int) and "\3" in patterns[p[0]]]
        rec = {}
        if runs:
            lo, hi = min(p[1] for p in runs), max(p[1] + p[2] for p in runs)
            for i, v in C.pieces(lo, hi - lo):
                rec[i] = frames.record(C.chart, C.dr, C.dc, v, "true" if v[276] == 2 else "false")
        yield m, frames.text(files[m], patterns, C.name, C.names, rec.__getitem__, trees)


def save(name, text, out):
    p = os.path.join(out, name + ".lean")
    os.makedirs(out, exist_ok=True)
    q = "%s.%d" % (p, os.getpid())                               # several calls may write into one folder at once: a file appears whole
    with open(q, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(q, p)


def group(job):
    c, wanted, out = job
    for m, t in texts(cylinder.Cylinder(c), wanted):
        save(full(c, m), t, out)


def groups():
    """the modules in groups: 25 with certificates, or all others of a cylinder; the large ones first"""
    out = []
    for c in cylinders():
        L, rest = [], []
        for m in inside(c):
            (L if re.fullmatch(r"L\d+|", m) else rest).append(m)
        out += [(c, L[i:i + 25]) for i in range(0, len(L), 25)] + [(c, rest)] * bool(rest)
    return sorted(out, key=lambda t: -len(t[1]))


def main():
    a = sys.argv[1:]
    if a[:1] == ["--names"]:
        print("\n".join(full(c, m) for c in cylinders() for m in inside(c)))
    elif a[:1] == ["--all"] and len(a) > 1:
        from multiprocessing import Pool
        with Pool(int(a[2]) if len(a) > 2 else 1) as pool:
            for _ in pool.imap_unordered(group, [(c, v, a[1]) for c, v in groups()]):
                pass
    elif len(a) == 2:
        for c, m in (a[0].rpartition("_")[::2], (a[0], "")):
            if os.path.exists(os.path.join(cylinder.DATA, c + ".zip")) and m in inside(c):
                return group((c, [m], a[1]))
        sys.exit("no module %s in this folder" % a[0])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
