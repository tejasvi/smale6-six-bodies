# Sheets over boxes in an end chart

152,887 Lean files `C147DBE1.L...`. They stand below the theorem `D3ASM1.LastThmR23`. Twenty more files of the same family hold definitions and general lemmas; they are in the library.

## What a file says

The equations are written in one chart with ten complex unknowns and three real parameters. The solutions over the region fall into classes, numbered in the names: `Ls39` is class 39. Each class is followed box by box over pieces of the region. The letter behind `L` names the piece: none, `a`, `b`, `e` the pieces near the start, `s` the large layer outside of them, `x` and `z` the joins.

* `T<number>` (61,866 files) holds the certificate of the solution over one box: centres of the ten unknowns as polynomials of degree two in the parameters, an approximate inverse of the linear part, radii, all as integers. The tests are evaluated by the kernel (`decide +kernel`). They say that for every parameter of the box a solution lies inside the discs.
* `U<number>` (61,866 files) takes larger radii for the same box: inside the larger discs there is no other solution.
* `P<number>` (27,217 files) compares pairs of boxes that touch, at most 22 in a file: on the common part both certificates speak of the same solution.
* `Sheet` puts the boxes of a class together: they cover the piece of the region, and their solutions join to one sheet. Large sheets are split: `SData` holds boxes, neighbours and the tree of cuts, `STab` or `TTab` the test that all other pairs are apart, `SR<number>` the rows for 48 boxes each. Sheets of middle size have `SheetBase` and `HC<number>` instead.
* `Kill` says of every solution of the sheet that one complex quantity (`EtilU`) lies in a triangle whose size depends on the parameters only: the property `TriHoldQ`, three real inequalities.
* `Lx<class>.Union` and `Lz<class>.Union` join the sheets of one class over neighbouring pieces to one record. For the largest class the facts at the common face are split into the files `H<number>` and `HAll`.

## How the texts are made

`bash make.sh MODULE OUT` writes the text of `MODULE` below `OUT` (a point in the name is a folder), `bash make_many.sh NAMES OUT` many at a time.

The files `T`, `U` and `P` of the pieces without a letter, `a`, `b`, `e` and `s` (150,648 files) are computed. For each of the 215 sheets `data/sheets.tsv` has one line: which of the 972 solutions at the double pair it starts from, the region, and how the search went (S a cut, L a leaf). From that `program/tube.py` finds every certificate again: it follows the solution to the middle of the box by Newton's method, takes the first and second differences in the parameters, the inverse of the linear part and how it changes, and rounds everything to integers. These numbers are guesses. The radii come from the exact test in integers, `program/exact.py`, the same as in Lean: they grow from 1 until every row of the test passes. For the files `U` the line of the sheet has one letter a leaf (by which factor the radii may grow), for the files `P` one bit a pair (which of the two tubes is shown to lie in the other). `program/texts.py` writes the texts.

The other 2,239 files (the joins and what belongs to them) are stored as texts, `data/sheets_as_texts.tar.zst`. `data/heads.txt` has a short name that stands in the comment of every published file.

Nothing in the numbers has to be believed: with a wrong number the kernel refuses the test.

## Does the same text come out?

Yes. All 152,887 texts were written by this folder and compared with the list of the Lean sources by SHA-256: every one is the same byte for byte. Of the computed files each was made anew from `data/sheets.tsv`.

The last digits of the guesses depend on numpy and on the kernels of its library for matrices. All files were made with the kernels for AVX2; `program/tube.py` sets them, so every x86-64 processor with AVX2 gives the same digits. With another numpy than 2.5 or without AVX2 the program writes nothing, says so and ends with code 3. The C library of the machine has no part in the digits: its versions differ in the last digit of the length of a complex number, so that one step is written out in `program/from_glibc.py` (from the GNU C Library 2.43, under its own licence, LGPL 2.1 or later). The whole comparison was made with the Python 3.13.5 of Debian 13, whose C library is 2.41.

## Versions and time

Python 3.13 or 3.14 with numpy 2.5 (2.5.5 was used), and `zstd` for the stored texts. A certificate takes a quarter of a second, a sheet's first file a second or two more; all files together some ten processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1, one file at a time with `--threads=1 -DElab.async=false --tstack=1048576`. The program reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 152,887 files 150,648 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
