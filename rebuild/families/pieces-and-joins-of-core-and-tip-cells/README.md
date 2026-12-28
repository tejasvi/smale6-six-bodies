# Pieces and joins of core cells and tip cells

These are texts, not a program: 31,545 Lean files of three packages, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a package holds. All of them stand below input 3.

* `CSL1` (14,511 files): pieces of the closing of single cells of the core. `CSL1.CZ10_17_31_12_0` is the kind `CZ`, the cell 10, 17, 31, the piece 12, 0; `m` in front of a number means minus. Four files, `EndN1`, `EndN2`, `MuV1` and `RBV2`, are general lemmas and tests that the pieces use.
* `CSL1J` (3,570 files): the files that join these pieces, for a whole cell (`C..`) or for a part of it (`S..`).
* `ZATL` (13,464 files): pieces of the closings beside the tip, tests on single boxes and the files that join them.

Files of these packages that many others import stand in the library and not in this list.

## Size

The compiled files take about 1 GB together. The packed size of the texts is not measured.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. A question mark in `MAP.tsv` means that the option was not checked for every file.

## What does not repeat to the byte

Nothing known for the texts.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 31,545 files 24,300 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
