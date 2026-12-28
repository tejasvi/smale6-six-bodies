# Stored boxes round a root, closed in strips of s, input 3

A program, grade A: it writes the same text byte for byte (344 files with a neutral head, see below). 57,855 files in three families: `X12Q1` (52,056), `FC1B3K` (2,709) and `FC1B3Z` (3,090).

    bash make.sh X12Q1.R103707.W_r3637_g0_s4 OUT

writes `OUT/X12Q1/R103707/W_r3637_g0_s4.lean`. Python 3 is enough. The folder reads nothing from outside of it.

## What such a file says

A stored box (`dP` in the text) has two real parameters, centre `pc` and half widths `h` in units of 2^-80, six polynomials `P` of degree 2 that follow a root of the equations over the box, and radii `rR`, `rI` round them. That the roots of a wider certificate `c` do lie there is a hypothesis of the theorem (`TightOK c dP`); other files prove it.

Theorem `kill` ends in `RG.RestBoxKillAll` of the points over this box with a third parameter s in one interval (`B0`): every end of a curve of solutions whose gauge point lies there is closed, apart from isosceles ends, ends with equal cubes and those of the condition `MonoACond`. Two hypotheses restrict it: the label of signs of the end, a number from 0 to 47, lies in a list (`hLab`; twelve labels in `X12Q1` and `FC1B3K`, eight in `FC1B3Z`), and a parameter t is larger than 0 in `X12Q1`, larger than 1/200 in the two others (`hLow`).

## What the program does

It carries Taylor models of order 2 with whole-number coefficients through a straight line program (`data/r5hk*.json`). Then it halves the interval of s, and after it those of t and of a further parameter u, until every piece is closed for every label, either by a closed formula (`data/k1npq_r5f_v2.json`) or by a condition on the roots (`data/qtail_*.json`). The trees of these pieces, the reason at each leaf and the Taylor models at nine places of the straight line program go into the Lean file. Lean computes the bounds again; the program is not trusted.

## Files

* `program/write_one.py`: from the name of a module to the call of the writer. The settings of the three families stand there.
* `program/gen_six_slabs.py`, `gen_all_labels.py`, `gen_eight_labels.py`: three editions of one writer, for `X12Q1`, `FC1B3K` and `FC1B3Z`. They cannot stand in for each other: the edition for `FC1B3Z` writes other texts for `FC1B3K`.
* `program/tm2mir_v1.py`, `gk_tm2_v1.py`, `gk_aa_v1.py`, `tm2_slp_mirror_v3.py`, `packtm_v2.py`: the arithmetic of the Taylor models and the packing of the numbers.
* `program/fast.py` and `tm2_core.c`: optional, see below.
* `data/rows/`: the 13,304 stored boxes, one file for each list that they come from; a line holds the number of the box in that list and the box.
* `data/x12q1_table.tsv`: record, row, g and list for `X12Q1`. `data/fc1b3_table.tsv`: for a number `T..` its list and its straight line program.
* `data/new_sums.tsv`: the 344 files with a neutral head: module, SHA-256 of the published text, SHA-256 of the text that this program writes.

Comments were taken out of the programs, and fixed paths were replaced by paths beside the program; nothing else was changed.

## Time, and the compiled core

In plain Python a file takes between 5 seconds and 25 minutes. A small C program does the same whole-number arithmetic about ten times faster:

    gcc -O2 -ffp-contract=off -o program/tm2_core program/tm2_core.c -lgmp

If `program/tm2_core` stands there, `make.sh` uses it; the bytes are the same. It needs the library GMP.

## What was compared

All 57,855 files were written by this program with the compiled core, on machines with AMD processors under Python 3.13.5, and the SHA-256 of each was held against the published list. None differs: 57,511 are the published texts, and the 344 files with a neutral head have the sums in `data/new_sums.tsv`. The whole run took about 1,000 processor hours.

## Neutral heads

The head comment of a file names the list from which its box comes. In 344 files of `FC1B3K` and `FC1B3Z` that name held the short name of a machine; the program writes it without that part, on the same line, and nothing else changes. With the old name put back, every one of the 344 texts has the SHA-256 of the published list; `data/new_sums.tsv` has both sums. The other 57,511 texts are the published ones.

## Versions

Python 3.13.5 and 3.14.4, nothing beyond the standard library. Lean 4.35.0 and Mathlib as for the whole proof.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker and an earlier edition of the program; it is part of the text and stays.
