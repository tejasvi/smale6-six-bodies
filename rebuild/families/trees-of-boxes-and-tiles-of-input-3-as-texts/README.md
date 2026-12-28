# Trees of small boxes and tiles in input 3, as texts

These are texts, not a program: 12 families that stand below input 3 (the core window, `CoreTopFinalV41`). They were written by several programs; the last column of `MAP.tsv` says in one sentence what a file of each family states, the fourth which families read it.

* `PHLN..`, `PHCQ..`, `PHLF..`, `GPH1`: a piece of a cell is cut by a tree into small boxes, and the kernel computes one test on every leaf.
* `F1SR..`, `F1SCT`, `C127EBSX..`: the tiles of a cover close to the face `s = 1` and in the top layer of the window: certificates of single solutions on a tile, and the closings that follow, the statement `RG.RestBoxKillAll` for a tile: every end of a curve of solutions whose limit point lies there satisfies the condition `Red9At` that the last step wants, apart from three special kinds that other files treat.

## Kinds of files

* 20,433 files `PHLN<n>..`: one hard lift of a certificate: a place of its box is cut by a tree into small boxes, the kernel tests every leaf (theorem ok), and the last file joins the places to the statement RestBoxKillAll for the cell of the certificate (theorem whole).
* 6,643 files `PHCQ<n>..`: one hard lift of a certificate: a place of its box is cut by a tree into small boxes, the kernel tests every leaf (theorem ok), and the last file joins the places to the statement RestBoxKillAll for the cell of the certificate (theorem whole).
* 4,963 files `PHLF<n>..`: one hard lift of a certificate: a place of its box is cut by a tree into small boxes, the kernel tests every leaf (theorem ok), and the last file joins the places to the statement RestBoxKillAll for the cell of the certificate (theorem whole).
* 4,148 files `GPH1..`: the quotients of the end equations on one chart of a band, and the conclusion for a box after its tree of smaller boxes has been gone through.
* 10,716 files `F<n>SRT..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 9,079 files `F<n>SRK..`: the top layer over one tile: the points of the tile and their mirror images under complex conjugation are excluded (KillR for both).
* 2,397 files `F<n>SRK<n>..`: the top layer over one tile: the points of the tile and their mirror images under complex conjugation are excluded (KillR for both).
* 6,716 files `F<n>SCT..`: 6,360 of them (`..T<n>MW<k>`, `..T<n>W<k>`) hold wide certificates of single solutions on one tile, tested by the kernel (test kcheckA); the other 356 (`..T<n>A`, `..T<n>C`) close tiles: the points of a tile and their mirror images under complex conjugation are excluded (KillR for both).
* 981 files `C<n>EBSX..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 979 files `C<n>EBSXA..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 2,264 files `C<n>EBSXD..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 1,684 files `C<n>EBSXDM..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).

77 more files of the same families stand in the library part and are not repeated here: `GPH1.BaseTreeV1`, `GPH1.BrStd0V1`, `GPH1.BrT3FaceV1`, `GPH1.BrT3SV1`, `GPH1.CellCovAppendV1`, `GPH1.CellPartV1`, `GPH1.CornCoverV1`, `GPH1.CornCoverV2`, `GPH1.ExclCornV1`, `GPH1.FChunkV1`, `GPH1.FRS.SplitV1`, `GPH1.FRatPV1`, ...

## The texts

71,003 names stand in `texts.list`, one a line, sorted. Every text was held against the published list of SHA-256 sums of the Lean texts before its comments were made neutral; the table beside the packs gives the sum of the text as it stands in the pack.
Together 15.7 GB plain and 1.11 GB packed (221 KB and 15 KB a file in the mean).

## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Before the texts were packed, words that belong to our workshop (paths, accounts, hours) were taken out of comments, line by line; the code is untouched and the number of lines is the same. Most of these comments leave no trace in a compiled file. Where Lean stores the comment (`/-! .. -/` or `/-- .. -/`), `MAP.tsv` says "stored head changed" with the number of such files: their compiled file differs from ours in this comment only.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 71,003 files 38,964 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
