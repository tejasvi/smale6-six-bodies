# Tiles of the moving frame that the program does not write: as texts

3,368,476 Lean files, each with its SHA-256 in the published list of the Lean sources: 3,220 whole tiles and 51,072 single files of 3,012 further tiles. `names/` lists them by kind, and `MAP.tsv` says what each kind of file states.

They are of the same kind as the files in the folder `tiles-interior`. Its page explains what a tile is, how its files belong together and how the numbers were found; a program there makes the files of a tile again from its record. It does not do that for the following files, so their texts are given:

* 1,028 large tiles (1,990,017 files): after the first texts of a tile had been written, the search put further cells into its plan or took them in another order, and the record keeps only the last state of the plan.
* 378 tiles (555,186 files) with a record of more than 2 MB: the program can make them, but it keeps all numbers of a tile in one process and asks for 30 to 600 GB of memory for one of them.
* 346 tiles (261,909 files) of an early form, for which the part of the program that writes the texts works in one process for an hour and more; they were left out when the program was run over all tiles.
* 5 tiles (1,125 files), `k19xm24p14q0_2_7`, `k19xm33p08q0_2_2`, `k23xm35p14_2_1`, `k29xp14m18_2_2`, `k29xp36m18_3_4`: the edition of the search program that made them was not kept.
* 4 tiles (28 files), `nm03m14_2_29`, `nm03m14_2_2931`, `np03m14_2_117`, `np04m17_2_89`: their records have a form that the program does not read.
* 1,459 further tiles (509,139 files) that the run of the program over all tiles had not begun or not finished when it ended, or of which no file had come out with the listed sum.
* 51,072 single files of 3,012 tiles that had not come out with the listed sum when that run ended (mostly files on two solutions that lie close together, and files of tiles whose record was mended afterwards); the other files of 2,579 of these tiles come from the program, those of 432 lie as texts in the folder `single-files-as-texts`, and six files of three tiles (`nm06p03_1_1`, `nm06p06_3_2`, `pm13p04_1_2`) in `tiles-interior-as-texts`.

Nothing in the proof depends on how a file was made: Lean checks every one of them.

## The texts

494 packs, 519 GB together (3,256 GB unpacked). `TEXTS.tsv.zst` beside the packs names the SHA-256 and the pack of every text. Every text has the SHA-256 that the published list gives for its module; no comment was changed. A module `A.B` lies at `A/B.lean`.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, with `-DElab.async=false`. A file reads no other file while it compiles. Within a tile the files X come first, then P and H, then V, then S, L, Q and W, then T, then Y and MMS.
