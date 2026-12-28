# Boxes without an end (curve I of input 3)

A program that writes 27,289 Lean files, `DJPCK.<set>.R<record>`, `.U<part>` and `.J`, byte for byte as they stand in the list of the Lean sources. They stand below `CoreTopFinalV41`.

## What the files say

A record gives, on a box of three real parameters, eight complex functions as polynomials with a radius around them; every solution of the outer equations near a curve lies in such a record. `R<record>` holds these numbers. For some boxes of a record the masses alone do not decide. There the files prove `NoEndP`: for all parameters of the box, all solutions of the equations and one of the two signs of the lift the two end equations do not hold together. A box is halved (`NoEndP.cut`) until one of three tests in exact integers passes:

* `NoEndP.mass`: the ratio of two masses is not real and positive,
* `NoEndP.leaf`: both end equations together, as polynomials in x > 0 with certified error, have no common root,
* `NoEndP.leafR`: the same in a form that stays regular where a mass goes to zero.

`U<part>` holds the pieces (up to 14 leaves a file), `J` puts them together to the theorems `h0`, `h1`, .., one for every box of the record.

## How to run it

    bash make.sh DJPCK.LW.R1160.U0 OUT

needs Python 3 with numpy and scipy, and zstd. A record file or a `J` file takes a second, a part file 4 to 100 seconds, some 40 on the average (measured on a busy machine).

`data/records.jsonl.zst` holds, one line a record, its numbers and the plan of its files: the boxes, how each is cut above the parts, and the name of every piece. The search below a piece, and all helping integers of the leaves, are found anew by the program: floating point and a linear program propose, exact integers decide (`program/leaf_search.py`; the integer arithmetic is the one of the Lean test, step by step).

## Settings: why a computer may give other last digits

The proposal comes from floating point, so its last digits depend on the processor, on the versions of the two libraries and on the C library of the system. The files were made with numpy 2.5.4, scipy 1.18.1, one thread, on two kinds of machines, with glibc 2.43 in its form for processors with fused multiply-add (x86-64-v3; Ubuntu 26.04 has this form and an ordinary one). In an ordinary build, whatever the version, abs, hypot and the root of complex numbers end in another digit now and then; `make.sh` lays `program/same_digits.c` in front, which computes them with the digits of ours, and for the cube root `program/cube_root_glibc.c`, which is taken from glibc 2.43 itself (LGPL-2.1-or-later, notice in the file) (tested with the Python 3.13.5 of Debian 13, glibc 2.41): this needs a C compiler (cc, gcc or clang). Without one `make.sh` stops with code 3, unless the C library is glibc 2.43 itself; `OTHER_DIGITS=yes` writes the text all the same, with other last digits. The field `arithmetic` of a record says for every box which one it was, and the program sets it by itself:

* `n`: processors with AVX2 only: `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES=X86_V4,AVX512_ICL,AVX512_SPR` (5,298 boxes),
* `w`: Intel processors with AVX-512: `OPENBLAS_L2_SIZE=2048` (9,306 boxes).

Both come out right on an AMD processor with AVX-512. On a processor without AVX-512 the program says so and stops with code 3 when a part file has a box of the second kind; `OTHER_DIGITS=yes` writes it all the same, with other last digits. Lean accepts such files (3 of 3 tried, written on an AMD processor without AVX-512), and the files above them hold (2 of 2 tried): Lean checks integers, not the way they were found. With other versions of the two libraries the digits can differ in the same way.

## Tested

All 27,289 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same (AMD processors with AVX-512). Before that:

For every one of the 14,604 boxes the first leaf was searched anew in both settings: each box has the leaf of our files in exactly one of them. All 1,752 files `R` and all 1,752 files `J` were written anew and have the SHA-256 of the list. Of the part files 686 were drawn by lot over all eight sets and written anew on an AMD processor with AVX-512: all 686 have the SHA-256 of the list.

## What it reads from outside

Nothing (`INPUTS.tsv`: none).

## Versions and options

Lean 4.35.0, Mathlib at commit 56a005855ea1, compiled with `-j 1 -DElab.async=false`. Nothing is read or started while Lean compiles these files.
