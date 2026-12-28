# Thirteen smaller packages below input 3

These are texts, not a program: 77,494 Lean files out of thirteen packages, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. Another 187 files of the same packages are definitions and lemmas; they are part of the library, and the lists `names/*_library.txt` name them. All of them stand below the closing theorem of input 3, `HREST.RestCellAllFinalV1`; some files of `K03HGBL` are used by input 2 as well.

## What a file says

Input 3 is proved cell by cell: a cell is a box of parameters, and over it all solutions of the equations are listed as tubes and then excluded, or closed by an estimate. The packages here are single steps of that work.

* `P1V`, `P2V`: one piece of a tube around two solutions that lie close together. The kernel computes one test on the integers of the file and it answers yes; `P1LT` and `P2LT` put the pieces together and exclude both solutions.
* `P2ET`: the same for pairs in a second system of coordinates: a short program and its trees of halvings, computed by the kernel.
* `RCMM`: one part of the subdivision of one box. The test walks through a tree of halvings and finds a reason at every leaf. The files with `_G` in the name put the parts of one box together.
* `LV6WTY1`: one clause of a table on one box, by a subdivision of the box.
* `HH3`: one record of a tube, with the statement `HoldTube` for it. `K03HGBL` reads these records: for each of the 108 sets of a tile it says that the set is excluded or that its number stands in the list of those that stay for the next step, and the same for its mirror image.
* `HVS3K`: every point of the sign class "Mono" with heavy masses whose block lies in the stated set lies in one of the excluded sets (`HvLeafKill`); with the narrower records behind it (`TightOKB4`).
* `P1H1BCPL..AG..G`, `P1H1BCPL..BG..G`: the theorem `RG.RestBoxKillAll` over the boxes of certificates, "no end over the box" in the words of the files. The predicate leaves out three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`), and it speaks of ends with positive masses and the further facts that `GBR9.Red9At` lists.
* `CLWB`, `INA1PR`: one tube with a heavy mass, or a part of it, is excluded or closed for one of the three classes.
* `HZRC`: a list of tests for one record of a tube, every one computed by the kernel.
* `PinTAGlue1`: windows of parameters inside one cell. 209 files (`..WT..`, `..WM`) have the theorem `kill`: `RG.RestBoxKillAll` for the points over the certified root of one record whose parameters lie in the window, with a label in the list of the file, in the sign class Mono with D0_2 and D0_3 not zero, and with a real positive ratio r_K. The other files belong to these proofs: the numbers (168 files, `Data`), the stages of the check, which the kernel computes for every box of a list and which answer yes (544 files, `S1`, `Hok..`, `C..`), and one lemma. (The line of `MAP.tsv` names the stages only.)

## Where the numbers come from

The long integers were searched, not derived: programs in floating point follow a solution, fit polynomials, look for an approximate inverse, halve a box until a reason is found at every part, round everything to integers and write them into the text. The proof uses only the integers that stand in the file and the tests that Lean computes on them. Nothing about the search enters it, and other numbers that pass the same tests would do as well.

## Size

Packed and sorted by name (`zstd -9 --long=27`) the texts take about 3.4 GB together. In KB a file, measured on the number of files in brackets:

| package | files | KB packed | measured on |
|---|---|---|---|
| `RCMM` | 30,271 | 0.7 | 6,250 |
| `P1V`, `P2V` | 17,646 | 72 | 15,761 |
| `HH3` | 8,659 | 24 | 6,675 |
| `HVS3K` | 5,252 | 10 | 5,145 |
| `LV6WTY1` | 3,542 | 13 | 3,109 |
| `P2ET` | 2,552 | 195 | 903 |
| `K03HGBL` | 2,450 | 0.4 | 373 |
| `P1H1BCPL..AG..G`, `..BG..G` | 3,737 | 37 | 3,737 |
| `CLWB` | 1,005 | 483 | 962 |
| `HZRC` | 989 | 270 | 466 |
| `PinTAGlue1` | 922 | 57 | 848 |
| `INA1PR` | 469 | 625 | 471 |

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

In two library files, `LV6WTY1.InstT1Tyus4V1` and `LV6WTY1.InstT1Tyus4G1V1`, the last line of the head comment named the folder in which the data were exported; here it names only the data file (`tyus4_B.json`, `tyus4g1_B.json`). The head comment is stored in the compiled file, so these two differ from ours in this line and in nothing else.

Nothing known for the texts: 44,705 of them were taken out of their archives and compared with their SHA-256, all the same. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page; the question mark in `MAP.tsv` says so.
