# Leaf trees over two mass parameters

Two small programs write the 33,145 files of the package `C143C10H3`. They stand below `C143NRTOP.SkelV7` in input 20 and treat a strip along the edge `m3 = 0` of the plane of two masses `m2`, `m3`: over every small box of the strip the zeros of the equations are followed as functions of the two masses, and each is shown to be of no interest for the proof.

## How it is called

    bash make.sh C143C10H3.RF7.C5.P0 OUT

writes `OUT/C143C10H3/RF7/C5/P0.lean`. It needs a C++ compiler (`g++` or `clang++`, C++17), `python3` (3.9 or later) and the command `zstd`, no library, and nothing from outside this folder. If the module belongs to a large box (`..M<box>..`), all files of that box are written. Many files at once: compile `program/leaves.cpp` once (the line stands in `make.sh`), name the result in the environment variable `LEAVES`, and call `python3 program/write_files.py OUT @LIST` with one module a line, or `python3 program/write_files.py OUT batch:RF7.C5` for a whole batch. With `-` in place of `OUT` only names and SHA-256 are printed. A leaf (see below) takes about a millisecond.

* `program/leaves.cpp`, `leaf.h`, `series.h`, `charts.h`, `coder.h`, `table7.h`: compute the certificates of a box;
* `program/write_files.py`: writes the texts from them; `program/head.lean`: the names that are opened and the three small lemmas at the head of every file;
* `data/leaves.b7.zst`, `data/leaves.tsv`: what is kept of each of the 85,398 boxes, and where it stands (seven bits a byte, see `table7.h`);
* `data/units.tsv`: for every file (or large box) the boxes in it, each with its form of the equations (`LC7` or `LC71`, two charts);
* `data/batches.tsv`: how much was put into one file and into one test, batch by batch.

## What a file says

A box is given by centre and half width in the two parameters, `m2c h2 m3c h3`, as integers in units of 2^-60; so are the centres of the zeros. Over it stands a list of trees, one tree for each zero:

* a **leaf** is a certificate: a polynomial of second degree in the two parameters with six complex components (the centre of the zero), six radii, and an approximate inverse of the matrix of derivatives, constant, linear or quadratic in the parameters. The test (`checkTM2LeafC`) shows with interval arithmetic in integers that there is exactly one zero in this tube at every point of the box (Krawczyk's test, row by row), and that it is of no interest: the leaf names the reason, 1 the tube is its own mirror image under complex conjugation, so the zero is real, 2 the square of the fifth mass is not real, 3 its real part is not positive, 4 a determinant is not zero;
* a **split** cuts the box into four quarters; the tubes of neighbouring quarters have to agree along the common edge.

A leaf is written as one natural number, `C143ONR.LeafPack.pLeaf (nat_lit N)`: the lowest 8 bits hold a width `W`, then follow the numbers in fields of `W` bits. The theorems of a file are evaluations by the kernel (`by decide +kernel`) of the test of a few leaves at a time, and the joins:

* `..P<k>`: many small boxes; in the name space `U<box>` the list `trees` and the theorem `trees_ok`, that the test is true for all of them;
* `..M<box>P<k>`: parts of a large box, at most 240 (or 160) leaves in each;
* `..M<box>Q<tree>` and `..Q<tree>_r<path>`: the upper nodes of a tree that was cut over several files;
* `..M<box>`: the whole list `boxTrees` of a large box and `boxTrees_ok`.

## Where the numbers come from

The centre of a leaf is the Taylor polynomial of the zero at the middle of the box, and the approximate inverse is the Taylor polynomial of the inverse of the Jacobian, each coefficient rounded to the nearest integer. So a leaf follows from its box, its chart and its zero. `leaves.cpp` computes it: Newton's method at the middle, then the coefficients of first and second degree from the linear equations. The equations of the two charts stand in `charts.h` as straight-line programs. All numbers are sums of two doubles (about 106 bits), and only the four operations of IEEE 754 are used in a fixed order, so every machine and every compiler gives the same integers (compile without `-ffast-math` and with `-ffp-contract=off`).

What cannot be computed is kept in `data/leaves.b7.zst`: the shape of the trees (a box was cut into quarters where its test failed), the reason of each leaf, the six radii, and a rough zero for the first leaf of every tree; the other leaves of a tree are reached from the leaf before. That is about 31 bytes a leaf (5,481,141 leaves, 166 MB), in place of some 2,500 digits in the certificate. In a few places the exact value lies within a hair of a half; then the integer of the file is the other neighbour, and this is noted too.

In a whole run all 33,145 files had the published SHA-256.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The files set `Elab.async` to false themselves. While Lean compiles them it reads nothing but the imported files and starts no program. Tried with g++ 15 and Python 3.13.
