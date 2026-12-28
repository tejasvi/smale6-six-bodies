# Finer sets of fold roots, closed on tilted boxes (input 3)

A program, grade A: it writes the same text byte for byte. 10,296 Lean files: the 10,137 modules `GP2NB.C<n>.FS_R<row>_k<k>_l<l>`, each for one set, and the 159 files of four sets that were cut in parts (`GP2NB.C13`, `C14`, `C14T`), which are kept as texts. As texts they have about 3.5 GB; this folder has 63 MB.

    bash make.sh GP2NB.C1.FS_R22_k82_l0 OUT

writes `OUT/GP2NB/C1/FS_R22_k82_l0.lean`. The folder reads nothing from outside of it.

## What such a file says

A line of `data/lines.xz` has, behind the name, 448 whole numbers: a box in three real parameters (the inverse square of one radius, the difference of two radii and a coordinate of a corner; centre and half widths in units of 2^-64), and round it six polynomials of degree 4 with radii. `FPK.FS.FSet` reads such a line as a set of blocks of masses and places; it is finer than the certificate of the whole row of fold pairs, whose box is cut into such lines.

Theorem `kw` has the form `InKW .two (FPK.FS.FSet X p h c)` (or `.three`): every block of the set, and of its sign partner, lies in `HDFIN.KW`, the set that the closing file of the row asks for. It has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that. Lean checks both sides, S and N, with its kernel, each on a tree of tilted boxes (`bS`, `bN`).

The numbers `p`, `h`, `c` themselves stand in the files `FPK.YD.R<row>.M<m>`, which the text imports.

## How a text is made

1. `data/sets.tsv.xz` has a line for each module: name, first 16 digits of the SHA-256 of its text, name of the set, text maker, search program, kind of processor, the setting that closed each side, and the names of its numbers.
2. A search program (`program/search`, six editions `a` to `f` in C++) covers the side S and the side N with boxes and prints one row for each.
3. A text maker (`program/text/print_a.py` to `print_e.py`) writes the two rows as a Lean file.

`make.sh` never writes a text with another checksum; it says so and ends with a fault. The programs are not trusted: Lean computes every bound again.

The cut sets: `data/kept.tsv` names their files, `data/kept/` has the texts, one after the other.

## Two kinds of processor

A search program built for AVX-512 (`v4`) and one built for AVX2 (`v3`) round differently in the last digits, so each file needs the kind with which it was searched. The 4,102 files of the kind `v3` can be written on every x86-64 processor with AVX2; the 6,035 of the kind `v4` need one with AVX-512.

## Versions

gcc and g++ 15.2.0 (package g++-15 15.2.0-16ubuntu1 of Ubuntu 26.04) and Python 3, no other package. The last digits of a search depend on the compiler and on the C library. So the folder has the assembler text of the twelve programs (`search_<x>_<kind>.s.xz`), written by that g++ from the sources beside it with

    g++ -O3 -DNDR=384 -march=x86-64-v3 (or -v4) -std=c++17 -fopenmp -include array -include memory -S

and `fixed_digits.c` with the library functions whose last digits differ between versions; your gcc only assembles and links. This happens at the first use of a program, into `OUT/.search`; for many files use one `OUT`, or name a folder in `SEARCH_PROGRAMS`, and run as many `make.sh` side by side as there are processors.

Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`.

## Time

One thread and less than 1 GB of memory a file. Measured on a busy machine: half of the files 2 seconds or less, nine of ten 12 seconds or less, two of them 11 minutes; all 10,296 files together 14 processor hours. The first use of a search program adds some seconds for putting it together.

## What was compared

All 10,296 files were written by this folder on a machine with AMD processors that have AVX-512, under Python 3.13.5, with the search programs put together from the texts in `program/search` by g++ 15.2.0. The SHA-256 of each was held against the published list: all are the same. Three files lie in `samples/`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Changes against the makers' programs

Comments were taken out, module names of the text makers were changed, and fixed paths were replaced by paths beside the program. The first comment of every text names makers and an earlier edition of the programs; it is part of the published texts and stays.

## Code of others

Two files in `program/search`, each with its notice at the top: `exp2_arm.c` (exp2, from Arm's Optimized Routines, MIT license) and `cube_root_glibc.c` (cbrt, from the GNU C Library 2.43, LGPL-2.1-or-later). `same_digits.c` and `complex_steps.c` (hypot, cabs, csqrt, complex product and quotient) were written for this release from published formulas.
