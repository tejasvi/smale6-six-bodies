# Records excluded at the heavy edge

A program with its tables. It writes the 14,811 Lean files of the package `HVRKB` (input 3), 5.4 GB, byte for byte but for one comment in 801 of them (see below); the tables take 112 MB.

## What the files say

Six bodies. A record (`RG.Eng.PCert`) belongs to a small box of two mass ratios and describes one solution for a cluster of four bodies: for each of six complex unknowns two polynomials of degree 2 in the two parameters (real and
imaginary part) with radii `rR`, `rI`, all of them whole numbers in units of 2^-80. The package has 778,715 records.

* `HVRKB.Prod..D<n>`, `..E<n>` (10,282 files): records that are excluded as a whole at the heavy edge. `DeadOK`, `DeadOK5`: there is no point whose parameters lie in the box and whose solution lies within the radii of the record, such
  that the ratio `bm5/bm1` of the four bodies is real and `r5` is positive. The test of a part of the box is computed by Lean's kernel in whole numbers (`cok..`).
* `HVRKB.Prod..M<n>` (1,931 files) and `..M<n>p<k>` (723 files with single tests of them): records of which a region stays; it is covered by boxes, and `recKill`: no end of a curve of configurations has its point in the set that belongs
  to the record (`HVRK.R5S.HvCellBoxH5s`: at the heavy edge, and for the branches that the file lists). `RG.RestBoxKillAll` says of which ends it speaks (the case that the proof calls (B)) and which it leaves out: `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`; other theorems of the proof treat them.
* `HVRKB.Comp..M<n>c` (1,875 files): the same for the records of such a file in the face region and in bands of the ratio m4/m0.

Whether the numbers are right is decided by Lean alone; nothing is proved by this program.

## What the program does

`data/part_NNN.xz` keep every text in a short form: the text itself without the twelve polynomials of its records. The polynomials are the Taylor polynomial, of degree 2, of the solution at the middle of the box, rounded to units of
2^-80. `program/roots.cpp` has the six equations and computes the solution and its derivatives with some 75 decimal places. It needs a rough start: for 764,722 of the records this is the record before it in the same text, for the others
twelve numbers of two or three digits. `program/records.py` puts the polynomials in, `program/print_texts.py` finds the module. The radii, and the numbers of the tests, stand in the short form as they are; they come from searches that are
not in this folder.

The texts are the same on every machine: the solutions are computed with far more places than are kept.

## Use

    bash make.sh HVRKB.Prod.RBLOL0.D0 OUT
    bash make.sh check OUT 8

`python3` (3.8 or newer, its standard library only), `g++` and the GMP library with its header (package libgmp-dev). The program is compiled at the first call. A record takes a thousandth of a second, all files together half an hour of
processor time. The program reads nothing outside this folder.

Result of `check`: 14,811 files, every sum right (Python 3.13.5, gcc 15, GMP 6.3).

## One comment that was cleaned

`data/new_sums.tsv` names 801 files in which one comment line was cleaned after the proof was compiled (the name of a maker in the line that says how a long file was cut); Lean does not keep this line in the compiled file, the number of
lines is the same and the code is untouched. Its fields: module, SHA-256 of the published text, SHA-256 of the text as it is written here. All others have the sum of the published list. The comments at the head of the files name the programs
that printed them and their makers; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program. Lean 4.35.0 with `-DElab.async=false`; whether every file was compiled with one thread was not collected.
