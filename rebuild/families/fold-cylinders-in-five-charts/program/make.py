#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module to OUT/<its path>.lean
make.py --all OUT [LANES]    writes the texts of all modules, LANES groups side by side
make.py --names              prints the names of all modules

The numbers of a certificate are computed again in floating point, on the way down the tree of its cylinder (cylinder.py), and every step of that is
written out (steps.py), so all machines give the same digits. The texts around them come from short recipes (frames.py)."""
import json
import os
import sys
import zipfile

import cylinder
import frames


def cylinders():
    return sorted(f[:-4] for f in os.listdir(cylinder.DATA) if f.endswith(".zip"))


def inside(c):
    """the modules of a cylinder: name -> does its text hold numbers of certificates"""
    t = json.loads(zipfile.ZipFile(os.path.join(cylinder.DATA, c + ".zip")).read("texts.json"))
    with_numbers = {k for k, p in enumerate(t["patterns"]) if "\3" in p or "\x0e" in p}
    return {m.replace("\1", c): any(isinstance(p, list) and p[0] in with_numbers for p in r) for m, r in t["files"].items()}


def texts(C, wanted):
    """module and text for the modules `wanted` of a cylinder"""
    patterns, files = C.texts["patterns"], {m.replace("\1", C.name): r for m, r in C.texts["files"].items()}
    nodes, known = None, {}

    def trees(t, cut, leaf):
        nonlocal nodes
        if nodes is None:
            nodes = C.places()
        if (t, cut, leaf) not in known:
            known[t, cut, leaf] = frames.tree(nodes, C.first[cylinder.TREES.index(t)], cut, leaf, C.names)
        return known[t, cut, leaf]

    for m in wanted:
        runs = [p for p in files[m] if isinstance(p, list) and isinstance(p[0], int) and ("\3" in patterns[p[0]] or "\x0e" in patterns[p[0]])]
        numbers = {}
        if runs:
            lo, hi = min(p[1] for p in runs), max(p[1] + p[2] for p in runs)
            numbers = dict(C.pieces(lo, hi - lo))
        yield m, frames.text(files[m], patterns, C.name, C.names, numbers.__getitem__, trees, C.chart)


def save(name, text, out):
    p = os.path.join(out, *name.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = "%s.%d" % (p, os.getpid())                               # several calls may write into one folder at once: a file appears whole
    with open(q, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(q, p)


def group(job):
    c, wanted, out = job
    for m, t in texts(cylinder.Cylinder(c), wanted):
        save(m, t, out)


def groups():
    """the modules in groups: 25 with certificates, or all others of a cylinder"""
    out = []
    for c in cylinders():
        M = inside(c)
        L, rest = [m for m in M if M[m]], [m for m in M if not M[m]]
        out += [(c, L[i:i + 25]) for i in range(0, len(L), 25)] + [(c, rest)] * bool(rest)
    return out


def main():
    a = sys.argv[1:]
    if a[:1] == ["--names"]:
        print("\n".join(m for c in cylinders() for m in inside(c)))
    elif a[:1] == ["--all"] and len(a) > 1:
        from multiprocessing import Pool
        size = lambda t: -os.path.getsize(os.path.join(cylinder.DATA, t[0] + ".zip"))
        with Pool(int(a[2]) if len(a) > 2 else 1) as pool:
            for _ in pool.imap_unordered(group, [(c, v, a[1]) for c, v in sorted(groups(), key=size)]):
                pass
    elif len(a) == 2:
        for c in sorted((c for c in cylinders() if c in a[0]), key=len, reverse=True):
            if a[0] in inside(c):
                return group((c, [a[0]], a[1]))
        sys.exit("no module %s in this folder" % a[0])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
