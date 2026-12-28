# Certificates of fold roots, closed on tilted boxes, second package (input 3)

A program, grade A: it writes the same text byte for byte. 1,302 Lean files, the modules `EFLC.<set>.<root>.M<m>c<c>` and, for certificates that were divided into several files, their parts `..p0`, `..p1` and so on. As texts they have 4 GB; this folder has 36 MB.

    bash make.sh EFLC.G1.F1_900150b3_m_L428.M0c3 OUT

writes `OUT/EFLC/G1/F1_900150b3_m_L428/M0c3.lean`. The folder reads nothing from outside of it. The first package, `E1L2KC`, stands in the folder `tilted-box-certificates`.

## What such a file says

A certificate follows one root of the equations over a small box in three real parameters by six polynomials of degree 4 with radii. Theorem `kw` has the form `InKW .two (FLW494.certSetS X .. T Rg)` (or `.three`): every block of the certificate, and of its sign partner, lies in `HDFIN.KW`, the set that the closing file of the row of fold pairs asks for. It has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that. Lean checks both sides, S and N, with its kernel, each on a tree of tilted boxes (`bS`, `bN`).

The box and the polynomials themselves stand in the files `FLW494.KS.<root>.M<m>`, which the texts import. Of a divided certificate `p0` has the polynomials, `p1`, `p2`, .. have the boxes, and the file without `p` has the two trees and the theorem.

## How a text is made

1. `data/lines.xz` has 448 whole numbers for each certificate: box and polynomials, at scale 2^-64. `data/certificates.tsv.xz` has a line for each certificate: name, first 16 digits of the SHA-256 of its text, text maker, the search and its setting for each side, word length, seconds for a part. `data/parts.tsv.xz` names the parts and their checksums.
2. A search program (`program/search`, seven editions `a` to `g` in C++) covers the side S and the side N with boxes and prints one row for each.
3. A text maker (`program/text/print_2.py`, `print_3.py`, `print_5.py`, `print_6.py`, `print_8.py`; `print_parts_6.py` and `print_parts_8.py` for several files) writes the two rows as a Lean file, or as several.

`make.sh` never writes a text with another checksum; it says so and ends with a fault. The programs are not trusted: Lean computes every bound again. `python3 program/make_text.py MODULE OUT all` writes all files of one certificate with a single search.

`data/kept.tsv` names the files of 20 certificates that are kept as texts, `data/kept/` has the texts: for them the search was not found again.

## Two kinds of processor

A search program built for AVX-512 (`v4`) and one built for AVX2 (`v3`) round differently in the last digits, so each side needs the kind with which it was searched. So 1,025 of the files need a processor with AVX-512. The other 228, and the 49 files that are kept as texts, can be written on every x86-64 processor with AVX2.

## Versions

gcc and g++ 15.2.0 (package g++-15 15.2.0-16ubuntu1 of Ubuntu 26.04) and Python 3, no other package. The last digits of a search depend on the compiler and on the C library. So the folder has the assembler text of the fourteen programs (`search_<x>_<kind>.s.xz`), written by that g++ from the sources beside it with

    g++ -O3 -DNDR=384 -march=x86-64-v3 (or -v4) -std=c++17 -fopenmp -include array -include memory -S

and `fixed_digits.c` with the library functions whose last digits differ between versions; your gcc only assembles and links. This happens at the first use of a program, into `OUT/.search`; for many files use one `OUT`, or name a folder in `SEARCH_PROGRAMS`, and run as many `make.sh` side by side as there are processors.

Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`.

## Time

One thread and less than 1 GB of memory a certificate. Measured on a busy machine: half of the certificates 48 seconds or less, nine of ten 155 seconds or less, the three dearest 18, 18 and 26 minutes; all 1,302 files together 15 processor hours. A call for one part of a divided certificate takes as long as the whole certificate, so call `make_text.py` with `all` there. The first use of a search program adds some seconds for putting it together.

## What was compared

All 1,302 files were written by this folder on a machine with AMD processors that have AVX-512, under Python 3.13.5, each certificate with a single search (`all`), with the search programs put together from the texts in `program/search` by g++ 15.2.0. The SHA-256 of each was held against the published list: all are the same. Three files lie in `samples/`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Changes against the makers' programs

Comments were taken out, module names of the text makers were changed, and fixed paths were replaced by paths beside the program. The first comment of every text names makers and an earlier edition of the programs; it is part of the published texts and stays.

## Code of others

Two files in `program/search`, each with its notice at the top: `exp2_arm.c` (exp2, from Arm's Optimized Routines, MIT license) and `cube_root_glibc.c` (cbrt, from the GNU C Library 2.43, LGPL-2.1-or-later). `same_digits.c` and `complex_steps.c` (hypot, cabs, csqrt, complex product and quotient) were written for this release from published formulas.
