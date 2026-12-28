#!/usr/bin/env python3
"""Counts the numbers of Section 3 of the paper from the list of cells.
Usage: count.py [CELLS.tsv.gz H.tsv.gz OTHER_CELLS.tsv]     (without arguments: the files beside this program)
A cell is left if no identity has a single term of least exponent and if its certificate gives a polynomial h with coefficients of both signs, or if it has no certificate."""
import csv, gzip, os, re, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
A = sys.argv[1:] or [os.path.join(HERE, "CELLS.tsv.gz"), os.path.join(HERE, "H.tsv.gz"), os.path.join(HERE, "OTHER_CELLS.tsv")]
if len(A) != 3: sys.exit(__doc__)
MONO = re.compile(r"(?:\d+|(?:\d+\*)?m[0-5](?:\^\d+)?(?:\*m[0-5](?:\^\d+)?)*)\Z")

def signs(h):
    """the signs of the coefficients of h, which is written as a sum of monomials in m0, ..., m5"""
    p = re.split(r" ([+-]) ", h); s = {"-" if p[0].startswith("-") else "+"}; t = [p[0].lstrip("-")] + p[2::2]; s.update(p[1::2])
    if not all(MONO.match(x) and not x.startswith("0") for x in t): sys.exit("not a sum of monomials: " + h[:200])
    return s

with gzip.open(A[1], "rt", encoding="utf-8", newline="") as f:
    H = {r["certificate"]: signs(r["h"]) for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)}
MAIN = ["7", "11", "47", "58", "88", "98", "29", "66", "94"]
n = Counter(); left = Counter(); rest = set(); classes = set(); seen = set(); used = set()
with gzip.open(A[0], "rt", encoding="utf-8", newline="") as f:
    for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
        key = tuple(r[k] for k in ("class", "tree_z", "tree_w", "on_the_leaf_of_O_z", "on_the_leaf_of_O_w", "least_terms"))
        if key in seen: sys.exit("a cell stands twice: class %s, cell %s" % (r["class"], r["cell"]))
        seen.add(key); classes.add(r["class"]); n["cells"] += 1; n[r["reason"]] += 1
        if r["reason"] == "single":
            if r["term"] == "-" or r["identity"] == "-": sys.exit("no term: class %s, cell %s" % (r["class"], r["cell"]))
            continue
        if r["reason"] == "certificate":
            used.add(r["certificate"])
            if len(H[r["certificate"]]) == 1: n["one sign"] += 1; continue
        elif r["reason"] != "none": sys.exit("unknown reason " + r["reason"])
        n["left"] += 1; left[r["diagram"]] += 1
        if r["diagram"] not in MAIN: rest.add((r["class"], r["cell"]))
if used != set(H): sys.exit("the certificates of the two files differ")
p = lambda a, b: print("%-78s %7s" % (a, format(b, ",")))
p("cells", n["cells"]); p("classes that have cells", len(classes)); p("cells with an identity that has a single term of least exponent", n["single"])
p("further cells with an identity sum c_i f_i = h(m)", n["certificate"]); p("   certificates", len(H)); p("   among these cells: all coefficients of h have the same sign", n["one sign"]); p("cells with neither", n["none"])
p("excluded for one of the two short reasons", n["single"] + n["one sign"]); p("left", n["left"]); print()
print("cells left, by diagram of Chang and Chen")
for d in MAIN: p("   " + d, left[d])
p("   the others", len(rest)); print()
with open(A[2], encoding="utf-8", newline="") as f: O = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
if len(O) != len(rest) or {(r["class"], r["cell"]) for r in O} != rest: sys.exit("OTHER_CELLS.tsv is not the list of the other cells")
print("reasons for the others"); why = Counter(r["reason"] for r in O)
for w in ("diagram excluded as a whole", "conjugation", "balanced triangle", "energy", "combination", "combination, with a computation", "balance of the ends"): p("   " + w, why.pop(w))
if why: sys.exit("unknown reasons %s" % dict(why))
