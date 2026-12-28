# Router cells of the neck, by selection trees

29,896 Lean files of the package `NPSOWN1`, as texts; `texts.list` has the names, `MAP.tsv` the kinds with their numbers. The 18 files of the package that a person wrote (definitions, lemmas, the closing theorem `NPSOWN1.NPSClosedV1`) stand in the library.

They belong to inputs 24 to 27. One region of the neck is covered by small cells of the three parameters. Over each cell the lead points of a solution lie in one of a few records, each a box with a list of certified cells inside it.

## What a file says

* `RCS2.<record>.<piece>.C<n>`: parts of the selection tree of one record: a tree that says which certified cell covers which part of the box of the record. The kernel checks the selection test on each part (theorems `h_0`, `h_1`, ..).
* `RCS2.<record>.<piece>`: the whole tree of the record, put together out of these parts, and the piece of the chart that follows from it (`R`). `RC` is the same in an older form.
* `LS2.<cell>` (older form `L.<cell>`): one cell of the router. The pieces of its records together give the theorem `leaf`.
* `OUTB2.K<n>`: boxes of the router that hold no point of the region.
* `QC..`, `QCH..`: the statements for the single cells of the cover, taken from the leaves, and for one hundred of them together.
* `CovNPSNV2C<n>`, `CovNPSPV2C<n>`: the parts of the tree that shows that the cells cover the region.

## Why texts

0.87 GB plain, 14 MB in one pack (sorted by name, long window): shorter than the tables that the programs read.

## Compiling

Lean 4.35.0. The options were not collected; the usual one stands in `MAP.tsv` with a question mark. The files read no data and start no program while Lean compiles them.

## Stored heads

The comments `/-! .. -/` at the beginning of the texts are part of the compiled files and stand as they were. They name the program that wrote the text and its maker by their short names.
