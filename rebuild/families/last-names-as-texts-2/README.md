# Single files of many packages: as texts

878 Lean files of 8 packages that no program of this release writes and that stand in no other folder. They go out as they are. `texts.list` names them all; `MAP.tsv` gives one line for every package with 40 files or more, and one for all smaller ones; the names of each line stand in `names/`.

## The packages

| package | files | what they are |
|---|---|---|
| `RTKC` | 835 | one certificate of the outer part on tilted boxes, in one file (names RTKC.KT and RTKC.KG): every block of the certificate and its sign partners lie in the set `HDFIN.KW` that the closing file of the row needs; theorem `kw`, with the one premise `hEq` (the ends of one special kind, equal cubes, are dealt with in other files) |
| `NRL1` | 11 | the numbers of one box in three parameters near one root of a limit equation: for each of the 108 to 120 classes of solutions a centre polynomial, an approximate inverse, radii, tests and keys (packed whole numbers), and the test of the kernel that the box has the stated form (theorem `box_ok`) of the packages Base1 and S1 |
| `H4BH1` | 10 | hand-written statements for a ring in the plane of one coordinate: the tests that exclude a box, the proof that each test is right, the cells of the ring and the lemmas that put the cells together to the statement over the whole ring |
| `NPBS3C` | 7 | the numbers of one box in three parameters near one root of a limit equation: for each of the 108 to 120 classes of solutions a centre polynomial, an approximate inverse, radii, tests and keys (packed whole numbers), and the test of the kernel that the box has the stated form (theorem `box_ok`) (boxes of a chart at a corner) |
| `C1L` | 5 | five certificates of the sets K4T1a, K4T2a, YH59 and YH61, written in another way than the 945,814 files of the folder certificates-from-place-and-root: over a box in three real parameters the kernel tests that there is one zero of the equations in each tube |
| `H17LP` | 5 | hand-written tests and lemmas for a pair of solutions in one tube: both members of the pair, or a piece of the tube in the coordinates of the pair, are excluded by certificates of one single solution |
| `NPBS3P` | 4 | the numbers of one box in three parameters near one root of a limit equation: for each of the 108 to 120 classes of solutions a centre polynomial, an approximate inverse, radii, tests and keys (packed whole numbers), and the test of the kernel that the box has the stated form (theorem `box_ok`) (boxes near a pair of solutions) |
| `FWSW` | 1 | a closed cell of the mass ratios beside a pole surface, in the chart in which the surface is a plane: every point of the cell lies in the masses of one record (a tree of halvings, evaluated by the kernel) |



## Where the numbers come from

Programs printed these files from the results of searches in floating point. Nothing about a search enters the proof: a file holds its numbers, as whole numbers or fractions, and Lean's kernel evaluates the tests on them. Other numbers that pass the same tests would do as well.

## Size

1.10 GB in 1 pack: sorted by name, `zstd -16 --long=27`, about 1248.0 KB a file. Every text was held against the published list of SHA-256 sums before it was packed, and every finished pack was read once more.

## Heads

The first comment of a file names the program that printed it and its maker by short names. It is part of the compiled file and stays as it is.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file and start nothing while they compile.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 878 files 36 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
