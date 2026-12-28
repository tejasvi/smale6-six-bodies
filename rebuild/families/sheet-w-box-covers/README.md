# Box covers of one sheet of the limit case with b = 2

34,049 Lean files `Shard_*`, all below the theorem of the module `CaseIpB2SheetWFinal_v1`. A program writes 34,040 of them again; nine were written by programs that are not kept, their texts lie in `data/texts` and `make.sh` hands them out.

## What a file says

Four real coordinates run over a box, given by eight integers in units of 2^-64. The box is halved again and again. Every part that remains is a leaf with a certificate: integers that let an interval test show that the equations have no solution there. The file holds the tree, the certificates in lists of ten, and the theorem `cover_ok`: the kernel computes that the leaves cover the box and that every certificate passes its test.

The name says where the box lies: `B1` to `B9` are the charts, `t0108` is a start box of the chart, `_s`, `_z`, `_w`, `_v`, `_u`, `_e`, `_f` (once `_a`) are cuts of a start box into smaller ones, and the last number counts the files of one run. `r13s` and `any` are charts with a second kind of certificate. Files `_e0000`, `_e0001`, .. are the parts that are decided while a chart is cut into start boxes.

## How the program works

`make.sh MODULE OUT` finds the run of the module in `data/runs.tsv` (5,046 lines: name of the run, chart, kind of certificate, start box, 1 if its files are numbered, edition, processor) and does the whole run, so it writes every file of that run:

1. A fast test in floating point with rounding outward proposes, for all open parts at once, which of them are done; the others are halved.
2. For each proposal an integer certificate is written down and tested by the same test that the kernel uses, compiled from Lean to a native program. If it fails, the part is halved again.
3. The tree is cut into the largest subtrees with at most 600 leaves (120 for the kind `r13s`), and each becomes one file.

`make_many.sh NAMES OUT [LANES]` does every run once and so writes all files named in `NAMES`, several runs at the same time.

Nothing is random and nothing depends on the number of processors. `edition` is 0, 1 or 2 where a step of the search was changed while the files were made. In the chart `B4P1_OUT`, 2 (the first five runs) is the general search that the other charts use, 0 and 1 are its own one, with another order in which three reasons are tried. In the kind `r13s`, 0 and 1 differ in the search for its second certificate.

## Folder

* `program/make_run.py` does one run; `program/gen/` holds the search and the writers.
* `program/oracle_c/` is the C code that Lean 4.35.0 wrote for the test (`program/oracle/` holds the Lean source of its main file, the other sources are modules of the library: `CaseIpB2KronTM2Defs_v1` and `CaseIpB2SheetW*_v1`). `make.sh` builds the native program from it once, with `leanc`.
* `program/digits/`: a small library with fixed last digits (see below).
* `data/runs.tsv` is the table of runs. It was read out of the files themselves: the files of a run fill its start box.

## Which processor

The approximate roots are cube roots taken by numpy, and numpy takes them in other steps on a processor with AVX-512. Most runs were made on such a processor (last column `a`), some without (`d`: the 125 runs `Shard_B7BULK_t0050_s..` and `Shard_B7BULK_t0170_s..`, without the finer cuts of them). `make.sh` switches AVX-512 off for the second kind. The inverse of a small matrix comes from OpenBLAS, inside numpy; `make.sh` names the kernels that it has to take, `SkylakeX` for the first kind and `Haswell` for the second, so that they do not depend on the processor either. On a processor without AVX-512 it writes the runs of the first kind too, says so and ends with code 3: some numbers of the certificates then have other last digits in many of the files. The run `Shard_B2_t0102`, made on such a processor: 16 of its 63 files came out with the published bytes, 47 with other last digits. Another run, compared line by line: 7 of its 10 files differ, in the certificates alone; the tree and the theorems are the same. Lean accepts these files all the same (4 of the 47, drawn by lot, tried), and the published file above them holds over them (4 of 4).

The length of a complex number, the cube root and the complex power come from the C library of the system, and its versions give other last digits. `make.sh` builds a small library with the digits of the GNU C Library 2.43 (`program/digits`, by `leanc`) and lays it in front of the system's own (`LD_PRELOAD`), so the files come out the same on older systems too.

## Foreign code

`program/digits/cube_root_glibc.c` and `program/digits/complex_power_glibc.c` are taken from the GNU C Library (LGPL-2.1-or-later); they carry its notices and say what was changed. `program/digits/same_digits.c` was written for this release out of published formulas.

## Versions and time

Python 3.13 or 3.14 with numpy (tried: numpy 2.5.3 and 2.5.4), `leanc` of Lean 4.35.0. A file takes about 20 seconds on one processor, all files together about 400 processor hours. The largest runs have several hundred files; with `ORACLE_PROCESSES=16` the check program works in sixteen pieces side by side, which changes no file, and a run of 400 files is done in half an hour. The files `_e..` of a chart take a minute.

## Tried

All 34,040 files of the program were written again, every run as the table names it, on AMD processors of two generations (Debian 13, Python 3.14.4, numpy 2.5.3), and have the bytes of the files that were compiled for the proof. 291 runs with 465 files, drawn by lot over all charts, kinds, editions and both processor forms, were made once more under the Python 3.13.5 of a plain Debian 13 (C library 2.41) with numpy 2.5.4: 465 of 465 files the same.

## What does not repeat to the byte

Nothing known, on processors with AVX-512. Without it many files of the runs marked `a` come out with other last digits (see above).

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## The C texts written by the compiler of Lean

The files in `program/oracle_c` were written by the compiler of Lean 4 out of modules of ours. They may hold specialised copies of functions of the library of Lean: Copyright (c) Microsoft Corporation, the Lean FRO and contributors, Apache-2.0; the licence text stands in THIRD_PARTY of this release.
