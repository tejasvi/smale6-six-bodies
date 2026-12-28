# Boxes and records of two strips: as texts

170,243 Lean files of input 3, below `HREST.ClosedAllV1`. They go out as they are, not as a program. `texts.list` names them all, `MAP.tsv` says for every kind of name what its files state. The other 33 files of the two packages `CORECL` and `RBCL`, definitions and lemmas, stand in the common library.

## What the files say

The two packages close two strips of the parameters. A strip is cut into records: a record is a box in one chart together with one root of a smaller system. A record is cut again into small boxes, each with a slab of the size.

* **Boxes** (`CORECL.K`, `KK`, `KN`, `KW`, `KWM`, `KWMK`, `KWMN` and `RBCL.SideBK`): for one small box and one slab the file holds tables of whole numbers and a list of cuts. The kernel evaluates the tests on them, and the theorem says that no end of a curve of configurations has its point over the root of the record in the box (`RestBoxKillAll`); other roots over the same parameters are the matter of other records. Some kinds of ends are left out in the statement itself; other theorems of the proof treat them. In some files this is said only of ends whose class stands in a list (hypothesis `hLab`). The topmost slab is cut in two by the value of one function, near 1 (`..N`) or not (`..F`); the file without a letter joins the two.
* **Tubes** (`CORECL.TightBK..`, `RBCL.TightB..`): certified enclosures of the root of a record over the small boxes of a grid. The boxes import them.
* **Records** (`CORECL.A`, `AK`, `AN`, `RBCL.SideA`, `SideBD`, `SideBE`, `SideBR`, `SideBZ`, `SideBF..`): all boxes of a record together, or what excludes a record or a piece of it at once: a mass ratio that is no positive number there. The statements on whole records and sides in `CORECL.A`, `AK`, `AN` and `CORECL.S` speak of points of the sign class "Mono" (`MonoGPn`). Some of them take the windows of the record as a hypothesis (the package `CORECLEB` and its like prove it).
* **Sides and tiles** (`CORECL.S`, `RBCL.SideBRowsG`, `SideBRowsF`): the records of one side of a strip, or of one tile, together. In `CORECL.S` and `SideBRowsF` no hypothesis is left; `SideBRowsF.T009P` is a step before `SideBRowsF.T009`, two of its four rows still have one.

## Where the numbers come from

Programs printed the files from the results of a search in floating point: tubes, cuts and tables, rounded to whole numbers. Nothing about the search enters the proof, only the numbers in the file and the tests that Lean evaluates on them. The texts pack very well (a thousand bytes a file), so they go out themselves in place of the programs.

## Size

8.26 GB plain, .17 GB as one pack: sorted by name, `zstd -19 --long=27`. Every text was held against the published list of SHA-256 sums before it was packed, and once more out of the finished pack.

## Heads

The first comment of a file names the program that printed it and its maker by short names. In 14,695 of the 170,243 files such a comment held a path or another word that says nothing to a reader; the word was taken out, the number of lines is the same and nothing else was changed. `MAP.tsv` says "stored head changed" there, `data/new_sums.tsv.zst` gives for each of these texts the published SHA-256 and that of the text as it goes out. Lean keeps this comment inside the compiled file, so their compiled files have our content but not the published sum.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file and start nothing while they compile.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 170,243 files 169,472 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
