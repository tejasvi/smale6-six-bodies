#!/usr/bin/env python3
"""Checks the dictionary between the 191 classes of the proof and the 117 diagrams of Chang and Chen (arXiv:2303.02853, Figures 3 to 6).
Usage: check.py [PRINTED_STATEMENT CLASSES.tsv PUBLISHED_DIAGRAMS.tsv]     (without arguments: the files of this release)
PRINTED_STATEMENT is a printed statement that contains the list classes6L: the classes are read from there, not from the dictionary.
Every pair (class, published diagram) is compared under all 720 renamings of the bodies and the exchange of the two colors."""
import csv, itertools, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
A = sys.argv[1:] or [os.path.join(HERE, "..", "inputs", "INPUT_21_c127c1.txt"), os.path.join(HERE, "CLASSES.tsv"), os.path.join(HERE, "PUBLISHED_DIAGRAMS.tsv")]
if len(A) != 3: sys.exit(__doc__)
P = [(a, b) for a in range(6) for b in range(a + 1, 6)]
G = list(itertools.permutations(range(6)))

def say(ok, text):
    print(("yes  " if ok else "NO   ") + text)
    if not ok: bad.append(text)

def classes(path):
    s = open(path, encoding="utf-8").read(); d = {}
    for k, e, zc, wc, orb in re.findall(r"\.r(\d+) : L6F1\.Diagram × ℕ\n   := \(\{ e := (\d+), zc := (\d+), wc := (\d+) \}, (\d+)\)", s):
        e = int(e); K = {(a, b): e >> 2 * (b * (b - 1) // 2 + a) & 3 for a, b in P}   # L6F1.pos a b = b (b - 1) / 2 + a, two bits an edge: 1 = z, 2 = w, 3 = both
        d[int(k)] = (K, frozenset(i for i in range(6) if int(zc) >> i & 1), frozenset(i for i in range(6) if int(wc) >> i & 1), int(orb))
    return d

def graph(z, w, zc, wc, base):
    K = {p: 0 for p in P}
    for bit, t in ((1, z), (2, w)):
        for x in ("" if t == "-" else t).split(): K[(int(x[0]) - base, int(x[1]) - base)] |= bit
    f = lambda t: frozenset(int(c) - base for c in ("" if t == "-" else t))
    return K, f(zc), f(wc)

def maps(X, Y):
    r = []
    for flip in (0, 1):
        K, z, w = X[:3]
        if flip: K, z, w = {p: (0, 2, 1, 3)[v] for p, v in K.items()}, w, z
        if sorted(K.values()) != sorted(Y[0].values()) or len(z) != len(Y[1]) or len(w) != len(Y[2]): continue
        for g in G:
            if {g[i] for i in z} == Y[1] and {g[i] for i in w} == Y[2] and all(K[a, b] == Y[0][min(g[a], g[b]), max(g[a], g[b])] for a, b in P): r.append((flip, g))
    return r

bad = []
num = lambda k: 0 if D[k]["Chang_Chen_number"] == "none" else int(D[k]["Chang_Chen_number"])
C = classes(A[0]); D = {int(r["class"]): r for r in csv.DictReader(open(A[1]), delimiter="\t")}
N = {int(r["Chang_Chen_number"]): graph(r["z_strokes"], r["w_strokes"], r["z_circles"], r["w_circles"], 1) for r in csv.DictReader(open(A[2]), delimiter="\t")}
say(sorted(C) == list(range(191)) == sorted(D), "191 classes in the print and in the dictionary")
say(sorted(N) == list(range(1, 118)), "117 published diagrams")
say(all(C[k][:3] == graph(D[k]["z_strokes"], D[k]["w_strokes"], D[k]["z_circles"], D[k]["w_circles"], 0) for k in C), "strokes and circles of every class as in the print")
M = {k: {n: maps(C[k], N[n]) for n in N} for k in C}; M = {k: {n: m for n, m in v.items() if m} for k, v in M.items()}
say(all(list(M[k]) == ([num(k)] if num(k) else []) for k in C), "every class is the published diagram that the dictionary names and no other, or none at all where it says none")
say(sorted(n for k in C for n in M[k]) == list(range(1, 118)), "every published diagram belongs to exactly one class")
say(all(not num(k) or (D[k]["colors"], D[k]["bodies_0_to_5_become"]) in [(("same", "exchanged")[f], "".join(str(i + 1) for i in g)) for f, g in M[k].get(num(k), [])] for k in C), "the renaming of the bodies and the colors given for each class carry it into the published drawing")
say(all(not num(k) or str(len(M[k].get(num(k), []))) == D[k]["number_of_such_maps"] for k in C), "the number of such renamings")
say(all(1440 // len(maps(C[k], C[k])) == C[k][3] == int(D[k]["labelled_diagrams"]) for k in C), "the number of labelled diagrams of every class (%d in all)" % sum(c[3] for c in C.values()))
print("ALL RIGHT" if not bad else "%d POINTS WRONG" % len(bad)); sys.exit(1 if bad else 0)
