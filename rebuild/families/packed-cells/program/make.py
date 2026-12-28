#!/usr/bin/env python3
"""make.py MODULE OUT [DATA]       writes the Lean text of one module <cell>.S<k> to OUT/<path>.lean
make.py --cell NAME OUT [DATA]  writes all S files of a cell, for instance  --cell HpH2P.Mz2063

An S file holds up to 300 small boxes of a cell, each packed into one whole number, and for each the proof by evaluation that its
test holds. DATA/<cell>.json says for every S file how many boxes it has, whether they are read mirrored (`flip`) and which form of
proof it has (`forms`: further imports, proof of a single test); DATA/<cell>.zip holds, box after box, the box, one zero, two radii,
seven scales, the number of the test and the kind of processor on which the numbers were found (`setting`: 1 with AVX-512, 0 without),
and for some boxes a few numbers with what has to be added to them (last digits that hang on parts of the zero below 2^-80). A box
that cannot be made in this way stands there as its packed number. Python alone is enough, and every machine gives the same text."""
import array
import json
import os
import sys
import zipfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leaf import leaf, SC

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "cells")
TYPE = {"f8": "d", "i8": "q", "u4": "I", "u2": "H", "u1": "B"}


def arrays(path):
    """the arrays of a table: an archive with one text file for each, <name>.<type>.<numbers a line>.txt, every line one row in hexadecimal digits"""
    A = {}
    with zipfile.ZipFile(path) as z:
        for f in z.namelist():
            name, kind, width = f[:-4].split(".")
            t = z.read(f).decode()
            if kind == "text":
                A[name] = t.split()
                continue
            a = array.array(TYPE[kind], bytes.fromhex(t))
            assert a.itemsize == int(kind[1])
            if sys.byteorder == "big":
                a.byteswap()
            A[name] = a
    return A


def text(module, flip, N, imports=(), proof="by decide +kernel"):
    """the Lean text of an S file out of its packed numbers; some files use a faster lemma for the single tests: its module and the proof with it"""
    s, n = "true" if flip else "false", len(N)
    L = ["import HpG354L.PackV3"] + ["import %s" % m for m in imports] + ["", "set_option Elab.async false", "", "namespace %s" % module, "open HpG354L.PackV1 HpG354L.PackV3", "",
         "noncomputable def D : List Nat := [%s]" % ",\n  ".join(N), ""]
    L += ["theorem c%d : tileOkK %s (nthD D %d) = true := %s" % (k, s, k, proof) for k in range(n)]
    L.append("theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel" % (n, s))
    chain = "e"
    for k in range(n - 1, -1, -1):
        chain = "all_stepK (D := D) (k := %d) c%d (%s)" % (k, k, chain)
    return "\n".join(L + ["set_option maxRecDepth 100000 in", "theorem ok : D.all (tileOk %s) = true :=" % s, "  " + chain, "", "end %s" % module, ""])


def packed(A, j, add):
    """small box j of a table as one whole number: the width w of its numbers in 8 bits, then the numbers in w bits each, 2 v for v >= 0 and -2 v - 1 for v < 0"""
    r, z = A["radii"][8 * j:8 * j + 8], A["zero"][14 * j:14 * j + 14]
    rcert, rtube = (sum(r[c + k] << 32 * k for k in range(4)) for c in (0, 4))
    f = leaf([(z[i], z[i + 1]) for i in range(0, 14, 2)], [int(v * SC) for v in A["box"][4 * j:4 * j + 4]], rcert, rtube,
             [int(v * SC) for v in A["scales"][7 * j:7 * j + 7]], A["test"][j], A["setting"][j] == 1)
    for p, v in add:
        f[p] += v
    z = [2 * v if v >= 0 else -2 * v - 1 for v in f]
    w = max(1, max(v.bit_length() for v in z))
    N = w
    for p, v in enumerate(z):
        N |= v << (8 + w * p)
    return "0x%x" % N


def make(name, files, data=DATA):
    """module name and text of these S files of a cell (all files for None)"""
    head, A = json.load(open(os.path.join(data, name + ".json"))), arrays(os.path.join(data, name + ".zip"))
    add, at = {}, 0
    for j, n in zip(A["add_box"], A["add_count"]):
        add[j] = list(zip(A["add_place"][at:at + n], A["add_value"][at:at + n]))
        at += n
    raw, at = dict(zip(A["raw_box"], A["raw_number"])), 0
    for k, h in head["files"].items():
        if files is None or k in files:
            N = [raw[j] if j in raw else packed(A, j, add.get(j, ())) for j in range(at, at + h["boxes"])]
            yield "%s.S%s" % (name, k), text("%s.S%s" % (name, k), h["flip"], N, *head["forms"][h["form"]])
        at += h["boxes"]


def main():
    a = sys.argv[1:]
    whole = a[0] == "--cell"
    name, part = (a.pop(1), None) if whole else a[0].rsplit(".S", 1)
    for m, t in make(name, None if whole else [part], *a[2:3]):
        p = os.path.join(a[1], *m.split(".")) + ".lean"
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(t)


if __name__ == "__main__":
    main()
