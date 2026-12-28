# Joins of tight records for boxes, and the edge leaves above them

24,829 Lean files of input 3, in three packages: `MPBR` (17,531 files), `MPBRL1` (6,114) and `W6own1` (1,184). Their 14,147 files `MPBR.Prod`, `MPBRL1.Prod` and `W6own1.Prod`, the packed records, are in the folder `tight-records-from-parent-boxes`, whose program computes them. 27 more modules with these names belong to the library.

## What the files say

A certificate `c` has a rectangle of two parameters, which stand for two mass ratios, and for every point of it a region of six complex unknowns. `CertOK0R c`: at every point of the rectangle the equations have a solution in this region, and no second one. A record `d` has a smaller rectangle and a narrower region. `TightOKR c d`: at every point that lies in both rectangles, each solution in the region of `c` lies in the region of `d`.

* The files `..Prod` in the other folder hold the records. Their theorems `tlist..` say: `TightOKR c d` holds for every record `d` of the list and every certificate `c` with `CertOK0R c` whose box data agree with those of the parent (`sameBoxB`). Other files have theorems `tight..`; they say in addition that every point of the parent's rectangle lies in the rectangle of a record.
* `Link..` and `Tok..` join these records to the certificates that other packages deliver. `Fact..` and `CertU` give facts about these certificates: the kind of the chart, positive mass ratios, existence and uniqueness.
* `Hv..`, `PH`, `HvAsm`, `SideH` use the joined records to close the heavy part of edge leaves, where the masses `m0 + m4` are at least 10^4 times the sum of the other four; `HvNBL` and `HvLeafT` close the light part too. All this is said only for ends of curves of solutions in the sign class "Mono" (`MonoPt`: `D2_4 * D0_1 = D1_4 * D0_2` and `D3_4 * D0_1 = D1_4 * D0_3`): the class is a premise (`MonoPt`, `GaugeMonoR`) or stands in the definition (`LeafCloseHM`, `LeafCloseM`, `HvLeafKill`, `bsMono`). Two kinds of steps have no condition on the signs: the closings in the files `HvNB` and the statements `lo..` in the files `PH`.
* `BD..`: every block in the set of a lift is dead (`BDSet`, `BlockDead`: its relations, a real ratio `bm5 / bm1` and `r5 > 0` cannot hold together). `Split..` cuts the rectangle of a lift into 16 records that cover it; 10 to 15 of them pass the test `sideCheckR`, and there the lift is dead.
* 27 files (three lines of `MAP.tsv`, "written by hand") have the definitions, the packed test and the steps from records to leaves.

`MAP.tsv` has one line for each kind of file.

## What the program does

`bash make.sh MODULE OUT` writes the text of one module, `bash make.sh ALL OUT 8` writes all of them with 8 processes, `bash make.sh CHECK 8` makes all of them, writes nothing and compares every SHA-256 with `data/sums.tsv.xz`. It prints saved texts and saved numbers; it is not the search that found the numbers. That search worked in floating point arithmetic and rounded its result to whole numbers. The proof does not depend on it, because Lean checks every number.

`data/` has the texts in blocks. In every text each number of 30 and more digits was replaced by a mark, and these numbers are kept in binary form. `data/blocks.tsv` says which modules stand in which block; the head of `program/fill.py` describes a block. The mark is a byte that occurs in no text, so the way back is exact.

## What was compared

All 24,829 texts were written again from `data/`, and every sum was compared. Everything repeats to the byte, on every machine.

* 22,420 texts have the SHA-256 of the list of Lean sources.
* 2,409 texts have a neutral head: a path or a remark was taken out of a comment. `data/new_sums.tsv` gives, for each of them, the SHA-256 of the list and the SHA-256 of the text as it is written here. These are all files of `MPBR.LinkB`, `MPBR.LinkBV`, `MPBR.HvNBL` and `MPBRL1.LinkO`, and `MPBRL1.S1PonV1`. The number of lines and everything outside comments are the same as in the text of the list; with the old comment each has the SHA-256 of the list.

The program reads nothing outside of this folder (`INPUTS.tsv`: none). Python 3.8 or later, no further packages (compared with Python 3.13.5). One file takes a few seconds, most of it for opening its block; for many files use `ALL`.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles these texts. The first comment of a text names the program that wrote it; these names mean nothing outside.
