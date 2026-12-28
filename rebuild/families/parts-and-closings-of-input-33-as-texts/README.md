# Parts of input 33 and of four other inputs: certificates, trees and junctions of many small families, as texts

These are texts, not a program: 22 small families. Most of them stand below input 33 (`D3ASM1.LastThmR23`); `ZJE` and `ZJN9358` below input 35, `MMC1L` and its sisters below inputs 24 to 27, `T49LH` and its sisters below inputs 30 and 31. They were written by many programs; the last column of `MAP.tsv` says in one sentence what a file of each family states, the fourth which families read it.

## Kinds of files

* 9,851 files `B1K09..`: parts of two sets of tubes that have a common mass hold the same zero there, or stand on a list of exceptions.
* 8,543 files `C<n>FKR..`: the single cells of one set of tubes against the cells of another at every common mass: rows that the kernel tests (chkRZ).
* 7,411 files `T<n>LH..`: for one class of solutions over a box of masses: none of them, but for those with a small u or w that the statement names, lies in a stated square of the plane (statement AtSc), by the test of a cone.
* 6,590 files `DomK<n>G..`: one cell: every leaf of its tree is tested, and a bound holds for all zeros in its tube.
* 5,042 files `EscK<n>G..`: one cell: every leaf of its tree is tested, and a given property holds for all zeros in its tube (killedS).
* 4,555 files `ZJE..`: one edge between two cells beyond a cut: at a common point of both boxes every zero in the pieces of the first cell lies in the pieces of the second (EEdgeEE).
* 4,184 files `ND<n>Z<n>..`: every listed cell lies inside each list whose masses hold the named parts.
* 2,353 files `ZJN9358..`: one node of a cover as an EscCell: the set that a tube proof certifies, with the facts that the join wants.
* 2,148 files `Z<n>C<n>BESCH..`: light leaves of tubes beyond a cut are excluded by tests on their distances, or by the test of a straight-line program.
* 2,143 files `CR<n>R..`: at every common mass every zero of one set of tubes is a zero of another set: the pairs with a common mass, their connected pieces and one tested mass in each.
* 1,990 files `S<n>R<n>U..`: every block of a tree is good for its cells.
* 1,480 files `L<n>FamBJ..`: junctions of the tubes of one family with their partners, for every path through the region.
* 924 files `R<n>dRes..`: inclusions between the tubes of neighbouring leaves of one branch, and tests of a positive quantity.
* 909 files `R<n>ESCA..`: cells of one sheet of real solutions: each is a closed set of masses with the facts on its tube, and its zeros are excluded.
* 828 files `MMC<n>L..`: 46 boxes with 18 files each: one with the numbers of 120 tubes and the test of the box (boxB), twelve with ten tests that the kernel computes, each for one tube, with the answer yes (chunkBC in 372 files, chunkBV in 168, chunkBU in 12), four that say that every tube is apart from the later ones (sepRB), and one that joins all this to the definitions reg and piece of the box.
* 785 files `Z<n>..`: a constant of the chart differs from zero.
* 753 files `B<n>K<n>L<n>..`: cells lie in the closed region that belongs to one root, and single tubes agree with one another (AgrM).
* 737 files `R<n>E<n>S..`: one box with two zeros at a strip beside a cut: its tube, its discs and the facts on them (TubeFacts, RootsK).
* 736 files `B<n>BE..`: cells of one piece of a curve: certificates that the kernel tests, and a given property of every zero in a cell (killedP).
* 734 files `L<n>FamBH<n>..`: the junction at the upper end of one tube of a family on one leg of a path.
* 79 files `B<n>SWP..`: some five to ten cells with one zero each: the certificate of each, tested by the kernel, and that the cell is held (HeldFW and its like: over every mass of the cell a zero, the only one up to a sign, and its exclusion).
* 16 files `B<n>SWWN..`: some five to ten cells with one zero each: the certificate of each, tested by the kernel, and that the cell is held (HeldFW and its like: over every mass of the cell a zero, the only one up to a sign, and its exclusion).

89 more files of the same families stand in the library part and are not repeated here: `B1BE.ChI2rTreeV1`, `B1BE.ChI2sTreeV1`, `B1BE.ChartRSV1`, `B1BE.JoinV1`, `B1BE.KillT1V1`, `B1BE.KillTQIV1`, `B1BE.KillTQV1`, `B1BE.MassRSV1`, `B1BE.MassSIV1`, `B1BE.OverlapV1`, `B1BE.OverlapV2`, `B1BE.TQXRSV1`, ...

## The texts

62,791 names stand in `texts.list`, one a line, sorted. Every text was held against the published list of SHA-256 sums of the Lean texts before its comments were made neutral; the table beside the packs gives the sum of the text as it stands in the pack.
The packs hold 65,013 texts, 21.7 GB plain and 4.88 GB packed: these, the 871 of the family `B40SFP`, which the folder `held-cells-of-one-chart-second-part` writes by a program, and 1,351 of the families `B<n>SWP`, `B<n>SN`, `B<n>SWWN` and `TMHKIC`, which the folder `certified-cells-of-twenty-three-families` writes.

## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Before the texts were packed, words that belong to our workshop (paths, accounts, hours) were taken out of comments, line by line; the code is untouched and the number of lines is the same. Most of these comments leave no trace in a compiled file. Where Lean stores the comment (`/-! .. -/` or `/-- .. -/`), `MAP.tsv` says "stored head changed" with the number of such files: their compiled file differs from ours in this comment only.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 62,791 files 49,127 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
