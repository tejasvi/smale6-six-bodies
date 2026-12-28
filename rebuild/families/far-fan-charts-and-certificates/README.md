# Fan charts of the far region (input 1): identities, charts and certificates, as texts

240,315 modules whose Lean texts go out as they are, in place of a program. `texts.list` has all names; `names/` has the same names by kind, one list for each line of `MAP.tsv`.

## What they are

The far region of input 1 is cut into charts. A chart has a root box in five parameters, and it is taken apart by 24 labels; a module of a chart carries the name of the chart, and most carry the number of the label (`NSWFanR2a_13_1BridgeL7_v1`: chart `R2a_13_1`, label 7). For one chart the modules say:

- `NSWFan..`: identities. Named quantities of the equations equal closed formulas in the coordinates of the chart, and the numbers at which the tests look have the value exp(k.L) times such a formula.
- `NSFanCore..`: the chart itself: coordinates, read-off of the parameters, logarithms and phases, the relations of the program that the tests evaluate, the conditions of a label, and at the end that no point of the chart carries the label.
- `NSFanK..`: certificates. On every box of a group one named integer interval test excludes a solution; the kernel evaluates the test (`chunkRangeOKM .. = true`). `NSFanKM..` is the same for nodes of the tree above the boxes (`killAtM .. = true`).
- `NSFanG..`: the boxes of the certificates together cover the root box (`CoverOK6`).
- `NSFanRing..`: for the ring charts, identities of the same kind as in `NSWFan..`.

Certificates of 280 charts, chart facts of 288 charts and identities of 486 charts are here. The other modules whose names begin with `NSFan` or `NSWFan` (definitions, the theorems that make the tests sound, small packages) are not in this list; they go out with the small families.

## Why texts

The charts are near copies of each other. Packed side by side, sorted by name, with a long window (`zstd --long=27`), the texts fold together: 81 GB of plain text become 1.85 GB. By kind: `NSWFan..` 166,475 texts in 51 MB; `NSFanCore..` 24,639 texts in 63 MB; `NSFanRing..` 184 texts in 1 MB; `NSFanKM..` 645 texts in 6 MB; `NSFanK..` 45,526 texts in 919 MB; `NSFanG..` 2,846 texts in 808 MB.

## Compiling

Lean 4.35.0 with Mathlib 56a005855ea1. A certificate takes about half an hour of one processor (an estimate from the size of the compiled files; there are 45,526 of them), all other modules of this list together less than 200 hours. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. No module of this list reads a data file or starts a program while it compiles.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 240,315 files 191,298 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
