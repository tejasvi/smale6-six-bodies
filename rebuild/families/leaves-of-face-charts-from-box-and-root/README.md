# Certified leaves of face charts, written again from box and root

247,251 of the 250,733 modules `C143L1.E4.L..` of input 3 come out of this folder byte for byte, 4,615,483 leaves in all. As texts they would take some 16 GB packed; the tables here have 50 MB.
The other 3,482 modules, with certificates of a second search, come out of the folder `leaves-from-best-trees-of-cuts`.

## What such a file says

A chart describes configurations near a double collision by six equations in six complex unknowns `B, E, D35, D12, D13, D23` over boxes of three real parameters `(ut, r, tau)`.
A root of the chart is one branch of its solutions; a tree of cuts divides the parameter box of a cell into leaves. A file holds the leaves of one root, up to 48 of them. For every leaf it has a
certificate of 642 whole numbers at scale 2^80, packed into one natural number: the box, the zero at its centre, twelve radii, the slopes of the zero, an approximate inverse of the matrix of
derivatives and the slopes of this inverse. Theorem `c<i>` says that the test `leafBool2` answers yes on leaf `i`: the Krawczyk test of the certificate holds, the two quantities that fix the branch have
positive real parts, so have two further ones that keep unknowns away from zero, the leaf box lies in the box of the certificate, and the unknowns lie in the rectangle of the root. Lean's kernel computes it (`decide +kernel`).

## How it is made here

`data/<chart>.tsv.xz` has one line a file: its name, the kind of processor (below), a start for the first zero with six decimals and further starts where the next leaf lies too far away, the boxes of the leaves, and the rectangle of the root.
`data/charts.json.xz` has the 48 charts: the six equations as text and as a graph, their printed derivatives, and the graph of the test. `program/leaves.py` computes the rest as the search did:

* the zero by Newton's method with at least 113 bits, rounded once at the end, so it does not depend on the start;
* slopes, inverse and slopes of the inverse in double precision, from the inverse of a 6 x 6 matrix, matrix products and central differences, step by step as numpy and its library did it in the search (`program/small_inverse.py`);
* the radii in whole numbers, from 1 upwards by a quarter until the test holds;
* then the text. In 42,157 files the proofs were exchanged later for faster checks of the same statements; the program makes the first text and changes it in the same way, since the stored head names the sum of the first.

`bash make.sh MODULE OUT` writes one file, `bash make.sh all OUT LANES` all of them; `python3 program/leaves.py check SUMS LANES` makes every text and holds its SHA-256 against a list (`module TAB sum`);
`python3 program/leaves.py sums OUT LANES` writes every text to a scratch file, reads it back and lists its SHA-256.
`samples/` has four files, one of each form of the proofs.

## What it needs, and how long it takes

Python 3.13 or later and nothing else (from 3.9 on it runs too, slower, because `math.fma` is missing there). A C compiler that knows `_BitInt` (gcc 14, clang 16) makes it fast, about 10 ms a leaf and one to two seconds for
a single file; without one the same steps run in Python, half a second to three seconds a leaf, with the same result. All files together take about 14 hours of one processor.

The search used numpy, whose last digits depend on the routines that its library OpenBLAS chooses for a processor, and it ran on two kinds of processors: 146,349 files have the digits of processors without AVX-512 (letter H in the table),
100,076 those of processors with it (S), 826 have leaves of both. `small_inverse.py` writes out the steps of both kinds, so neither numpy nor a certain processor is needed to get these digits back. What is left of the machine: powers of real
numbers come from the C library (`pow` of glibc, 2.41 and 2.43 tried), and a processor with a fused multiply-add (since about 2013) makes `fma` fast.

The folder reads nothing from outside of itself (`INPUTS.tsv`: none).

## What was compared

All 247,251 texts were made by this program (Python 3.14.4, glibc 2.43, `root.c` and `radii.c` compiled by gcc 15.2) and their SHA-256 compared with the list of sources: every one is equal. An earlier form of the program that called numpy
itself, with the routine set by hand for every file, had given the same 247,251 texts. Three charts (6,188 files) also with the Python 3.13.5 and glibc 2.41 of a plain Debian 13: the same; 18 files drawn over all charts there without
the compiled parts: the same.

## Heads

The stored heads (`/-! .. -/`) name the programs that printed the file; they stay as they are, so every text has the sum of the list of sources. Lean 4.35.0 with the Mathlib of this release; options of the
command line `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles such a file, and starts no program.
