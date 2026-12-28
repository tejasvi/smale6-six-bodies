#!/usr/bin/env python3
"""make.py MODULE OUT [DATA]       writes the Lean text of one module <cell>.S<k> to OUT/<path>.lean
make.py --cell NAME OUT [DATA]  writes all S files of a cell, for instance  --cell R1CP.C0

An S file holds up to some 300 small boxes of a cell, each packed into one whole number, and a proof by evaluation that their tests
hold, four (in some files eight) boxes at a time. DATA/<cell>.json says for every S file how many boxes it has, whether they are read
mirrored (`flip`) and how many of them stand in one proof (`together`). DATA/<cell>.zip (an archive of number lists in hexadecimal digits) holds, box after box, the box, one zero, two radii, seven scales and the number of the
test, and for some boxes a few numbers with what has to be added to them (last digits that hang on parts of the zero below 2^-80).
A box that cannot be made in this way stands there as its packed number."""
import json
import os
import struct
import sys
import zipfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leaf

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "cells")


def pack(f):
    """the 455 whole numbers of a small box in one: the lowest byte is the width, then the numbers one after the other, 2 v for v >= 0 and -2 v - 1 for v < 0"""
    z = [2 * v if v >= 0 else -2 * v - 1 for v in f]
    w = max(1, max(v.bit_length() for v in z))
    N = w
    for p, v in enumerate(z):
        N |= v << (8 + w * p)
    return "0x%x" % N


def arrays(path):
    """the lists of a table: an archive with one text file for each, <name>.<type>.<numbers a line>.txt, in hexadecimal digits, the lowest byte first"""
    A = {}
    with zipfile.ZipFile(path) as z:
        for f in z.namelist():
            name, kind, width = f[:-4].split(".")
            t = z.read(f).decode()
            if kind == "text":
                A[name] = t.split()
                continue
            b = bytes.fromhex(t)
            A[name] = struct.unpack("<%d%s" % (len(b) // int(kind[1]), {"f8": "d", "u4": "I", "u2": "H", "u1": "B", "i4": "i", "i8": "q"}[kind]), b)
    return A


def numbers(name, files, data):
    """file, place and packed number of the small boxes of these files"""
    head, A = json.load(open(os.path.join(data, name + ".json"))), arrays(os.path.join(data, name + ".zip"))
    start, at = {}, 0
    for k, h in head["files"].items():
        start[k] = at
        at += h["boxes"]
    add, at = {}, 0
    for j, n in zip(A["add_box"], A["add_count"]):
        add[j] = list(zip(A["add_place"][at:at + n], A["add_value"][at:at + n]))
        at += n
    raw = dict(zip(A["raw_box"], A["raw_number"]))
    for k in files:
        for i in range(head["files"][k]["boxes"]):
            j = start[k] + i
            if j in raw:
                yield k, i, raw[j]
                continue
            z, r = A["zero"][14 * j:14 * j + 14], A["radii"][8 * j:8 * j + 8]
            rcert, rtube = (sum(v << (32 * n) for n, v in enumerate(r[c:c + 4])) for c in (0, 4))
            f = leaf.leaf([(z[n], z[n + 1]) for n in range(0, 14, 2)], [int(v * leaf.SC) for v in A["box"][4 * j:4 * j + 4]], rcert, rtube,
                          [int(v * leaf.SC) for v in A["scales"][7 * j:7 * j + 7]], A["test"][j])
            for p, v in add.get(j, ()):
                f[p] += v
            yield k, i, pack(f)


def text(module, flip, N, c):
    """the Lean text of an S file out of its packed numbers; the tests of c boxes stand in one proof"""
    s, n = "true" if flip else "false", len(N)
    at = list(range(0, n, c))
    L = ["import R1CP.ChunkV1", "", "set_option Elab.async false", "", "namespace %s" % module, "open HpG354L.PackV1 HpG354L.PackV3 R1CP.ChunkV1", "",
         "noncomputable def D : List Nat := [%s]" % ",\n  ".join("nat_lit " + x for x in N), ""]
    L += ["theorem c%d : ((D.drop %d).take %d).all (tileOkK %s) = true := by decide +kernel" % (j, a, c, s) for j, a in enumerate(at)]
    L.append("theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel" % (at[-1] + c if at else 0, s))
    chain = "e"
    for j in range(len(at) - 1, -1, -1):
        chain = "all_chunkK (D := D) (a := %d) (c := %d) c%d (%s)" % (at[j], c, j, chain)
    return "\n".join(L + ["set_option maxRecDepth 100000 in", "theorem ok : D.all (tileOk %s) = true :=" % s, "  " + chain, "", "end %s" % module, ""])


def make(name, files, data):
    """module name and text of these S files"""
    head, N = json.load(open(os.path.join(data, name + ".json"))), {k: [] for k in files}
    for k, i, n in numbers(name, files, data):
        N[k].append(n)
    for k in files:
        h = head["files"][k]
        assert len(N[k]) == h["boxes"]
        yield "%s.S%s" % (name, k), text("%s.S%s" % (name, k), h["flip"], N[k], h["together"])


def main():
    a = sys.argv[1:]
    whole = a[0] == "--cell"
    name, part = (a.pop(1), None) if whole else a[0].rsplit(".S", 1)
    out, data = a[1], a[2] if len(a) > 2 else DATA
    files = list(json.load(open(os.path.join(data, name + ".json")))["files"]) if whole else [part]
    for m, t in make(name, files, data):
        p = os.path.join(out, *m.split(".")) + ".lean"
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(t)


if __name__ == "__main__":
    main()
