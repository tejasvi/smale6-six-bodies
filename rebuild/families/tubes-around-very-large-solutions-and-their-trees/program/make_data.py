"""make_data.py TREE LIST STARTS OUT LANES: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

TREE holds the texts as MWBT013/<part>/<file>.lean, LIST has one line a text: module TAB SHA-256. STARTS has one line a part: part, zero, conjugate or not, kind of steps, start
(three numbers for the masses, the twenty of the solution there) and the tree of the boxes as a word; the starts are those of the search, the word was read out of the tree
expressions in the files P<n> and T0000 of the part.
OUT/parts.tsv        part, kind of steps, chart (nine powers, three constants, root box), start, word
OUT/radii/<part>.xz  for every certificate, in the order of the numbers of the boxes, its ten radii and ten bounds
OUT/texts/<part>.xz  all other files of the part as they are;  OUT/sums.tsv.xz: module, SHA-256
"""
import collections
import glob
import hashlib
import lzma
import multiprocessing
import os
import re
import sys

TREE, LIST, STARTS, OUT, LANES = sys.argv[1:5] + [int(sys.argv[5])]
sums = dict(l.rstrip("\n").split("\t")[:2] for l in open(LIST))
starts = {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in open(STARTS)}
for d in ("radii", "texts"):
    os.makedirs(os.path.join(OUT, d), exist_ok=True)


def read(name):
    with open(os.path.join(TREE, *name.split(".")) + ".lean", "rb") as f:
        b = f.read()
    if hashlib.sha256(b).hexdigest() != sums[name]:
        raise SystemExit("another sum: " + name)
    return b


def pack(path, b):
    with lzma.open(os.path.join(OUT, path), "wb", preset=9 | lzma.PRESET_EXTREME) as f:
        f.write(b)


rest, files = collections.defaultdict(list), collections.defaultdict(list)
for name in sorted(sums):
    m = re.fullmatch(r"MWBT013\.(\w+)\.C\d{4}", name)
    (files[m.group(1)] if m else rest[name.split(".")[1]]).append(name)

def one(part):
    chart, radii, number = set(), [], []
    for k, name in enumerate(files[part]):
        t = read(name).decode()
        if int(name[-4:]) != k:
            raise SystemExit("a file is missing before " + name)
        n = [int(x) for x in re.findall(r"^namespace \S+\.n(\d+)$", t, re.M)]
        if len(n) != 24 and k + 1 != len(files[part]):
            raise SystemExit("not 24 certificates: " + name)
        number += n
        field = lambda key: re.findall(r"^  %s := \[(.*)\]$" % key, t, re.M)
        chart |= {(a.replace(",", ""), b.replace(",", "")) for a, b in zip(field("G"), field("rhoC"))}
        radii += [a.replace(",", "") + " " + b.replace(",", "") for a, b in zip(field("rd"), field("ell"))]
        if set(re.findall(r"^  degUsed := (\d+)$", t, re.M)) != {"6"}:
            raise SystemExit("another degree: " + name)
    if number != sorted(number) or len(radii) != len(number) or len(chart) != 1:
        raise SystemExit("order or chart: " + part)
    root = re.search(r"def root_0 : Bx := ⟨\((\d+), (\d+), (\d+)\), \((\d+), (\d+), (\d+)\)⟩", read("MWBT013.%s.Fr0000" % part).decode()).groups()
    a, b = chart.pop()
    _, zero, conjugate, kind, start, word = starts[part]
    pack("radii/%s.xz" % part, "".join(r + "\n" for r in radii).encode())
    return "\t".join((part, kind, "%s %s %s" % (a, b, " ".join(root[i] for i in (0, 3, 1, 4, 2, 5))), start, word)) + "\n"


with multiprocessing.get_context("fork").Pool(LANES) as pool, open(OUT + "/parts.tsv", "w") as out:
    out.writelines(pool.imap(one, sorted(files)))
for group in sorted(rest):
    pack("texts/%s.xz" % group, b"".join(b"\x1e" + n.encode() + b"\n" + read(n) for n in rest[group]))
pack("sums.tsv.xz", "".join("%s\t%s\n" % x for x in sorted(sums.items())).encode())
print("parts", len(files), "computed", sum(map(len, files.values())), "stored", sum(map(len, rest.values())), "MAKE_DATA_END")
