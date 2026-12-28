# Stored boxes round a root, closed on the first strip of s, input 3

A program, grade A: it writes the same text byte for byte (one file with a neutral head, see below). 517 files `B2FRLVT<list>L<line>G0S0E8` and `B2FRLVT<list>L<line>G0S0E8C<digits>`, 2.4 GB as texts; this folder has 2 MB. It is the sister of the folder `root-boxes-closed-in-strips`, for boxes that did not close there in one piece.

    bash make.sh B2FRLVT601L457G0S0E8C2502 OUT

writes `OUT/B2FRLVT601L457G0S0E8C2502.lean`. Python 3 is enough. The folder reads nothing from outside of it.

## What such a file says

A stored box (`dP` in the text) has two real parameters, centre `pc` and half widths `h` in units of 2^-80, six polynomials `P` of degree 2 that follow a root of the equations over the box (twelve, for real and imaginary parts), and radii `rR`, `rI` round them. That the roots of a wider certificate `c` do lie there is a hypothesis of the theorem (`TightOK c dP`); other files prove it.

Theorem `kill` ends in `RG.RestBoxKillAll` of the points over this box with a third parameter s between 0.2294 and an upper end (0.35, or 0.<digits> when the name ends in `C<digits>`): every end of a curve of solutions whose gauge point lies there is closed, apart from isosceles ends, ends with equal cubes and those of the condition `MonoACond`. The hypotheses `hLab` and `hLow` restrict it: the label of signs of the end, a number from 0 to 47, is one of 16, 20, 24, 28, 32, 36, 40, 44, and a parameter t is larger than 1/200. `hS12W` says which of two square roots is meant.

## What the program does

It carries Taylor models of order 2 with whole-number coefficients through a straight line program (`data/r5hkYKGcprog_V1.json`) on each piece of the box; the pieces come from a tree of cuts of the two parameters (`t1`), 1 to 55 of them. Then it halves the interval of s, and after it those of t and of a further parameter u, until every piece is closed for every label, by a simple bound, by a closed formula (`data/k1npq_r5f_v2.json`) or by a condition on the roots (`data/qtail_*.json`). The trees, the reason at each leaf and the Taylor models at nine places of the straight line program go into the Lean file. Lean computes the bounds again; the program is not trusted.

The tree of cuts of the box was found by a search that cut the pieces where the rest failed; the tables hold its result, and the bound for t (`T`) that was used with it.

## Files

* `program/write_one.py`: from the name of a module to the call of the writer; the settings stand there. `program/gen_from_tree.py`: the writer, one edition later than those of the sister folder.
* `program/tm2mir_v1.py`, `gk_tm2_v1.py`, `gk_aa_v1.py`, `tm2_slp_mirror_v3.py`, `packtm_v2.py`: the arithmetic of the Taylor models and the packing of the numbers.
* `program/fast.py` and `tm2_core.c`: optional, see below.
* `data/table.tsv`: module, list and line of the box, sigma, interval of s, T, tree of cuts. `data/rows/`: the 517 stored boxes, one file for each list that they come from. `data/new_sums.tsv`: the file with a neutral head.

Comments were taken out of the programs, and fixed paths were replaced by paths beside the program; nothing else was changed.

## Time, and the compiled core

In plain Python a file takes between 20 seconds and some 20 minutes. A small C program does the same whole-number arithmetic about ten times faster:

    gcc -O2 -ffp-contract=off -o program/tm2_core program/tm2_core.c -lgmp

If `program/tm2_core` stands there, `make.sh` uses it; the bytes are the same. It needs the library GMP.

## What was compared

All 517 files were written by this program with the compiled core on a machine with AMD processors, and the SHA-256 of each was held against the published list: all are the same (for the one with a neutral head: with the old name put back). Two files were also written in plain Python, on another machine. Two files lie in `samples/`.

## Neutral head

The head comment of a file names the list from which its box comes. In one file, `B2FRLVT410L2G0S0E8`, that name held the short name of a machine; the program writes it without that part, on the same line, and nothing else changes. `data/new_sums.tsv` has the SHA-256 of the published text and that of the text which this program writes. The other 516 texts are the published ones.

## Versions

Python 3.13.5 and 3.14.4, nothing beyond the standard library. Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`. While it compiles such a file, Lean reads nothing but the imported modules.

## Stored heads

The head comment of every file names a maker and an earlier edition of the program; it is part of the text and stays.
