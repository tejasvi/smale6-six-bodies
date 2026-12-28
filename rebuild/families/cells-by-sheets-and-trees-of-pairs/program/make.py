#!/usr/bin/env python3
"""make.py MODULE OUT           writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --part NAME OUT       writes all modules of one part, for instance  --part HpH1bR.C6230R53
make.py --list                all modules of the folder, one name a line

There are two kinds of parts: cells (HpH1bP.C..) and trees of pairs (HpH1bR.C..). The leaves are made by computation out of the
tables data/sheets/ (files S0, S1, ..) and data/pairs/ (files D000, D001, ..); all other modules are stored as they are in
data/texts/. Plain Python is enough, and every machine gives the same digits."""
import json
import lzma
import os
import re
import sys
import tarfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
sys.path.insert(0, HERE)
import pairs
import sheets
from zeros import In


def store(kind, part):
    """the table of a part: head (JSON) and the streams of its files, stream by stream"""
    p = os.path.join(DATA, kind, part + ".xz")
    if not os.path.exists(p):
        return {}, None, b""
    b = lzma.open(p).read()
    n = int.from_bytes(b[:4], "little")
    h = json.loads(b[4:4 + n])
    return h["files"], h["streams"], memoryview(b)[4 + n:]


def streams(files, names, blob, which):
    """the streams of one file"""
    at, out = 0, {}
    for k, s in enumerate(names):
        for f, v in files.items():
            if f == which:
                out[s] = bytes(blob[at:at + v["bytes"][k]])
            at += v["bytes"][k]
    return out


def write(out, module, text):
    p = os.path.join(out, *module.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8", newline="") as f:
        f.write(text)


def computed(part, files, names, blob, which):
    module, v, s = part + "." + which, files[which], In(streams(files, names, blob, which))
    if which[0] == "S":
        # the makers' matrix library worked in two ways, with AVX-512 and without; the table says which one a file needs
        F = sheets.decode(v["leaves"], s, v["processor"] == "avx512")
        return module, sheets.text(module, [sheets.pack(f) for f in F], v["flag"], v["imports"], v["proof"])
    F = pairs.decode(v["leaves"], s, v["signs"])
    return module, pairs.text(module, [sheets.pack(f) for f in F], v["signs"], v["radius"])


def stored(part, wanted=None):
    p = os.path.join(DATA, "texts", part + ".tar.xz")
    if os.path.exists(p):
        with tarfile.open(p, "r:xz") as t:
            for m in t:
                name = m.name[:-5].replace("/", ".")
                if wanted is None or name == wanted:
                    yield name, t.extractfile(m).read().decode("utf-8")


def parts():
    return sorted({re.sub(r"\.(tar\.)?xz$", "", f) for k in ("sheets", "pairs", "texts") for f in os.listdir(os.path.join(DATA, k)) if f.endswith(".xz")})


def main():
    a = sys.argv[1:]
    if a == ["--list"]:
        for p in parts():
            for kind in ("sheets", "pairs"):
                for f in store(kind, p)[0]:
                    print(p + "." + f)
            for name, _ in stored(p):
                print(name)
        return
    if len(a) != (3 if a[:1] == ["--part"] else 2):
        sys.exit(__doc__)
    whole = a[0] == "--part"
    name, out = a[-2:]
    part = name if whole else ".".join(name.split(".")[:2])
    files, names, blob = store("sheets" if part.startswith("HpH1bP.") else "pairs", part)
    which = name[len(part) + 1:]
    if whole:
        for f in files:
            write(out, *computed(part, files, names, blob, f))
        for m, text in stored(part):
            write(out, m, text)
    elif which in files:
        write(out, *computed(part, files, names, blob, which))
    else:
        for m, text in stored(part, name):
            write(out, m, text)
            return
        sys.exit("%s is not a module of this folder" % name)


if __name__ == "__main__":
    main()
