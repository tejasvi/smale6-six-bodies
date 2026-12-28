# Certificates and tight records, computed from their boxes

A program with its tables. It writes 30,942 Lean files of input 3, 29.7 GB, byte for byte but for comments in 6,380 of them (see below); the tables take 515 MB. The packages: `HFEA` (6,453 files), `P77BRSR` (6,515), `F2H1` (9,056),
`F2H2` (2,161), `F2H3` (1,420), `F2RS` (2,649), `F2REB` (2,302), `F2REH2` (386). Six more files `HFEA` stand in the library of the release.

## What the files say

The proof looks at four of the six bodies that stay together at an end of a curve of configurations. For two mass ratios r2, r3 their six unknowns a, e, f, d12, d13, d23 solve six equations with complex coefficients; in many files the
two parameters are half the sum and half the difference of r2 and r3.

* A certificate (`RG.Eng.Cert`): a box of the two parameters; for each unknown a middle and two slopes, and a radius for the real and one for the imaginary part, all of them whole numbers in units of 2^-80. `CertOK0R`: at every point of
  the box the equations have exactly one solution within these radii; `XOKE`: they have one, and no four bodies with the data `MonoAData` belong to a solution there, unless they are isosceles.
* A tight record (`RG.Eng.PCert`): a smaller box and polynomials of degree 2 with smaller radii. `TightOKR c d`: on the box of d every solution within the radii of c lies within those of d.

`P77BRSR` treats 145 cells of the parameters. Its files hold 2,166,377 certificates. Each cell has 108 lists of them, one for each root, with trees that show that the boxes of a list cover the cell. The kernel computes that the regions of
two different roots have no point in common. The last file of a cell (`kill`): no four bodies with the data `MonoAData`, with |a| on the side that belongs to the cell, have their parameters in it, unless they are isosceles.

`HFEA` treats certificates of other packages at the heavy edge. Each one is cut into parts with a tight record each; for a part either the kernel computes that bm5/bm1 is no positive real number there (`DeadF`), or the
record is one of those that files of `HFB` and `HFR2` close. Out of the parts: the whole set of the certificate is closed at the heavy edge (`HVRF.FL.HvLeafKill`, which speaks only of points of the sign class "Mono") and in the face region (`RG.RestBoxKillAll`).

`F2H1`, `F2H2`, `F2H3`, `F2RS`, `F2REB`, `F2REH2` do the same for certificates in the face region: parts with tight records, tests on them, and out of them that no end of a curve of configurations has its point in the part of the
certificate's set that lies in this region. The definition of `RG.RestBoxKillAll` says of which ends it speaks (the case that the proof calls (B)) and which it leaves out: `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`; other
theorems of the proof treat them.

Whether the numbers are right is decided by Lean alone; nothing is proved by this program.

## What the program does

`data/part_NNN.xz` keep every text in a short form: the text itself without the numbers that can be computed again.

* The polynomials of a record are the Taylor polynomial, of degree 2, of the solution at the middle of the box. `program/roots.cpp` computes the solution and its derivatives with some 75 decimal places from a rough start: twelve numbers of
  two or three digits, or the record or certificate before it in the same text. This holds for all 1,209,550 records, and for the middles
  of all certificates of `P77BRSR`.
* The slopes of the certificates, and the inverse matrices with their derivatives beside the records (`Y..`, `YD..`: 2,386,796 of them, 72 or 144 different numbers of 17 digits each), had been made in double precision. The program repeats the steps of
  that calculation one by one: numpy's inverse of a 6 x 6 matrix and its products (`program/small_steps.h`), the formulas of the derivatives in the order in which an algebra system had printed them (`program/matrix_steps.h`), some with the rows of the equations times powers
  of 2, and for
  certificates with a large d23 the same in another chart, whose third unknown is taken back in whole numbers (`link` in `program/records.py`). So all digits come out as they stand in the texts: 2,341,327 of the matrices, and the slopes of
  2,126,479 certificates. The others stand in the short form as they are, or as differences of the last places.
* The radii, and the numbers of the tests, stand in the short form as they are; they come from searches that are not in this folder.

The texts are the same on every machine with AVX2 and fused multiplication (most since about 2013): the solutions are computed with far more places than are kept, and in the steps in double precision each operation is rounded by itself
(`-ffp-contract=off`; where the old calculation had fused operations, `fma` is written). Without these instructions the powers (`pow`) of the C library have another last digit in a few cases; then about nine files of a hundred come out with
another sum, and `make.sh` says so.

## Use

    bash make.sh HFEA.HBD.B387 OUT
    bash make.sh check OUT 8

`python3` (3.8 or newer, its standard library only), `g++` and the GMP library with its header (package libgmp-dev). The program is compiled at the first call into OUT (some four seconds), so many names go best into one OUT, or as `@LIST`. A record or certificate takes one to three thousandths of a second, all files
together some two hours of processor time. The program reads nothing outside this folder.

Result of `check`: 30,942 files, every sum right (Python 3.13.5, gcc 15, GMP 6.3).

## Comments that were cleaned (neutral head)

`data/new_sums.tsv` names 6,380 files whose comments were cleaned after the proof was compiled (names of places and notes of our own work); the number of lines is the same and the code is untouched. Its fields: module, SHA-256 of the
published text, SHA-256 of the text as it is written here. All others have the sum of the published list. The comments at the head of the files name the programs that printed them and their makers; these short names have no other meaning.
The field "stored head changed" of `MAP.tsv` means that Lean keeps the changed comment in the compiled file.

## Compiling

A file reads nothing but its imported modules and starts no program. Lean 4.35.0 with `-DElab.async=false`; whether every file was compiled with one thread was not collected.
