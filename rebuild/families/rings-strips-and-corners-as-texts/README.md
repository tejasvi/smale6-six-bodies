# Rings, strips and corners: eighty-nine packages as texts

This folder names 169,703 Lean modules that go out as texts, 1.5 GB packed: eighty-nine packages, four single files of input 1, and 323 files of the closing part beside the 39 statements. The packages belong to several inputs of the closing theorem (2, 3, 20, 24 to 27, 33, 35 and pieces beside them). `MAP.tsv` has one line
for each package and each single file: the number of its files (171,875 with those that stand in the library), who uses them and what such a file says.

## Why texts

The programs that wrote these files read certificates that were searched. A table of these certificates would be no smaller than the texts, or the packages are so small that a program would cost more than it saves.

## The larger groups

* **Rings near a corner of the chart K1** (`K1REHB2`, `K1REH3`, `K1REFB2`, `K1REFB2C`, `K1REF`, `K1BAND`, `K1GZA`, `K1GZB`, `K1GZG` and their kits; inputs 24 to 27). The leaves in which the kernel checks the tubes of
  the first five stand in the package `K1RE1`, a folder of its own. The files here say of the records of one such leaf that their groups are disjoint, that their pieces satisfy the clause of the
  certificate, and that each record counts for its slot; the covers of the slots stand in `K1REFB2C`. `K1BAND` and `K1GZ..` hold leaves and facts of the band and of the far roots.
* **Sides of the wedges of input 3** (`K10S`): sixteen boxes a file.
* **Chambers and slabs of input 3** (`K4RCE`, `K4RCF`, `K4SE`, `K4SP`) and **strips of one mirror pair of cells** (`HGMAsm1`). The sets that `K4RCE` closes hold only points of the sign class Mono
  with `m4 <= m0/20` (`WinM` in its statements).
* **Pair leaves around a fold** (`K45BR`, `K45BRSeam`, input 20), **tiles of single cells** (`K9333C1R`, `K9333C1F`, `K4SLV`, `K2Cells`, `K3SB`; inputs 33 and 35), **unions round curves**
  (`K0610CU`, `K0365CU`, `K0263CU`, input 33).
* **Four single files of input 1** (`K4CapsQh0EReduction_v1`, `K4CapsQh0EPiecesC_v1`, `K4CapsQh0EFinal_v1`, `K8QpSmall_v1`): slots of the far field near 1, -1, I and -I.
* **One corner of the closing part** (`K4SCornerBCovT_..`, `K4SCornerBChartAT_..`): lists of boxes on which the kernel runs a leaf test, for all labels and roles, and the file that collects them.

## The packs

| pack | bytes | texts |
|---|---|---|
| `rings-strips-and-corners_00.tar.zst` | 463585275 | 43861 |
| `rings-strips-and-corners_01b.tar.zst` | 519495400 | 51612 |
| `rings-strips-and-corners_02b.tar.zst` | 501575664 | 73903 |
| `rings-strips-and-corners_03.tar.zst` | 4366 | 4 |
| `rings-strips-and-corners_04.tar.zst` | 41034 | 323 |

`packs.tsv` gives their SHA-256; `table.tsv.zst` says for every module the SHA-256 of its text and its pack. Each pack is a plain tar file, packed with zstd; the text of the module `A.B.C` is the member
`A/B/C.lean`. One text comes out with

    zstd -dc --long=28 rings-strips-and-corners_00.tar.zst | tar -xf - --occurrence=1 K10S/BS1C000860A/P066.lean

Three texts lie in `samples/`.

## What Lean reads while it compiles these files

The text and the files that it imports: none of these texts names a program or a data file. A few of them use commands of the library that only write definitions (`pkq_cols`, `packed_tt`).

## What comes out the same

* Every text was held against its SHA-256 in the list of the release. In 5,636 of them words about our work (a folder, an hour, a name of a group) were taken out of comments; `changed_heads.tsv` gives the module, the
  sum before and the sum after. Nothing but comments is changed. Where Lean stores such a comment (field 5 of the map says so), the compiled file has another SHA-256 than ours, with the same theorems and proofs.
* We do not know for every file with which options it was compiled; `-DElab.async=false` is right for most.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 171,875 files 114,734 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
