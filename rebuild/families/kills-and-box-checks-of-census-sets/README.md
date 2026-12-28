# Kills and box checks of census sets, input 3

A program, grade A: it writes the same text byte for byte. 17,057 of the 17,061 files of the package HE2EQ, 211 MB of text, out of 50 KB of tables.

    bash make.sh HE2EQ.KP_mix1TPLAIN_k0_b139 OUT

writes `OUT/HE2EQ/KP_mix1TPLAIN_k0_b139.lean`. `bash make_many.sh NAMES OUT` writes all files that the file NAMES names, one name a line.

## What such a file says

A census of the solutions of the chart equations stands in other files as certificates: each gives a box of the variables, packed polynomials and a test in whole numbers. These files draw the conclusions for each certificate, with one or two evaluations by Lean's kernel each.

* `P2_<chart>_k<k>_b<number>` (7,040), `P2Q_<record>` (2,478), `P2QB_<batch>` (431): `CornerChecks` or `CornerChecksQ`: on the box of the certificate the variable `a2` and the denominators `P`, `e` and `d35` of the chart do not vanish, and the certificate passes its test. In `P2_` for the 16 or so certificates of a batch, in `P2Q_` for one packed record, in `P2QB_` for up to 25 of them.
* `KP_<batch>` (6,473), `QKill_<batch>` (531): `RG.RestBoxKillAll {p | p.1 ∈ certSetR .. false}`, or `true`: no end of a curve of solutions has its point on side A, or B, of the set of the certificate, whatever the masses, apart from three special kinds of ends. Two kinds of kills occur; the texts call them `t1` and `mu`.
* `QKillXM2_..` (82) and `QKillColl_..` (22): the same for records in the charts of two equal masses and of two bodies that fall together.

The charts are named by the class of the equations (mix1, mix2, mix3), the way in which the parameters are scaled (T, U) and the kind of the clusters (PLAIN, PLSE, PLSD, COLL).

## What the program does

`program/print_files.py` prints a file from its name and, for each record, the kinds of its kills. `data/<kind>.tsv.xz` has one line a file: for `kills` two letters a record (t, m, or n where the side stays open and goes to other files), for `checks` the number of certificates, for the packed records their names, and for `P2Q_` the tag and the corners of the box that the comment of the file shows. The numbers of the certificates themselves are not here: they stand in the imported files `EQCZ.CCert..` and `TM2OX..`.

Python 3, its standard library only, any processor. `bash make.sh all OUT [LIST]` writes every file and holds it against a list of sums: 4 seconds in one process.

## What was compared

All 17,057 files were written by `bash make.sh all` of this folder, and the SHA-256 sums of the written files held against the published list: every one is the same (Python 3.13.5 and 3.14.4). `make_many.sh` with the names of all files wrote the same files. A changed letter in a table gave another sum for the one file concerned. Each of the 17,061 names stands in exactly one line of `MAP.tsv`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker and a program; it is part of the text and stays.

## The other four files

`HE2EQ.X2SemV1`, `X2TreesV2`, `X2LDropV1` and `X2MDropV1` were written by hand: definitions and lemmas for the charts of two equal masses. They go out as texts (`texts.list`).
