# Boxes of the far region with one light body, and what joins them (part of input 33)

This folder covers 101,902 Lean files. 35,203 of them are written by the programs here, byte for byte. The other 66,699 join them and are given as texts: `texts.list` names them, the packs beside this folder hold them (`zstd -dc --long=27 PACK | tar -xf -`), and the table `TEXTS.tsv.zst` there gives for each text its SHA-256 and its pack.

## What a file says (the 35,203)

A region of three real parameters is cut into boxes. On a box the equations have solutions in five classes, called `11`, `1w`, `w1`, `ww` and `ww2`. A file holds, for one box and each class, the certificates of the solutions as whole numbers (centre, linear part, radii) and the theorems that the integer tests on them hold: `ok_<class>` for the test of the whole class, `gB_<class>` and `js_<class>` for the conditions that the joining files need. All tests are evaluated by the kernel (`decide +kernel`). `MAP.tsv` names the kinds: boxes beside the fold of the solution curve, a strip along it, a band of small third mass, a strip between the fold and the outer zone, and the outer zone in two charts.

## How to make a file

    bash make.sh FarS0W1H1.FoldNU.NU100424 OUT        one text
    bash make.sh all OUT                              all 35,203

`data/leaves.tsv` has one row for each file: module, program, settings, arguments. The arguments are the box (exact fractions or whole numbers over powers of two); nothing else about a file is stored. `program/make_text.py` looks up the row and starts the program. The programs look for centres in software floating point with 60 digits and more (mpmath), round them to whole numbers and test every inequality exactly before they write the text. `program/notes/FOLD_S0_DATA_v1_copy.txt` holds the points of the fold curve from which the search starts. The programs read nothing outside of this folder.

## Versions and time

Python 3 with mpmath 1.3.0 and nothing else (tried with Python 3.14.4 on two generations of AMD processors and with two versions of the C library: the same texts). 1 to 10 seconds a file on one processor, about 50 hours for all. Lean 4.35.0 and Mathlib at commit 56a005855ea1, options as in `MAP.tsv`.

## What does not repeat to the byte

Nothing known. 1,760 files, every twentieth of the whole table, and 96 more, twelve of every kind with the programs as they stand here, were written again: all had the SHA-256 of the list of sources.

## What was changed in the programs for this release

The folder in which a program looks for its helpers is now found from the place of the program, the lines that allowed only certain output folders are gone, and notes to colleagues in the head comments are left out, and so is one import (numpy) that nothing used. The calculations are untouched.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 101,902 files 101,892 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
