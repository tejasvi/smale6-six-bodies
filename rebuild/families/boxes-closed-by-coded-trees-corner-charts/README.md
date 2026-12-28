# Boxes closed by coded trees, corner charts

42,742 Lean files `G4HCL.*`. They stand below the closing file `CaseIpB2SliceFinalTop_v14`. The folders `boxes-closed-by-coded-trees`, `boxes-closed-by-coded-trees-further-charts` and `slices-four-parameters-coded-trees` have the same kind of files for other charts.

## What a file says

- `G4HCL.<chart>.P<unit>_<number>` (37,355 files): closes some 20 to 60 boxes of one chart. A box has eight ends, two for each of four real parameters, as integers in units of 2^-40 (`BoxClosed_<chart> <eight ends>`). The proof stores a tree as one long hexadecimal number: it halves the box, and every last part has a certificate. The kernel reads the tree and checks all certificates in one evaluation (`by decide +kernel`). What a closed box gives stands in the theorem `boxClosed_GC<chart>_sound` of its chart, one of the other files below (for `G4HCL.G0KCAofK..`: `boxClosed_GCG0KCAof_sound` in `G4HCL.G0KCAofSound`): the equations of the chart have no solution at a point of the box that meets the conditions of that theorem: the complex coordinate, whose real and imaginary part are the last two of the four parameters, lies in a disc of stated radius around 0, and a further condition says where the chart is used.
- `G4HCL.<chart>.M<number>` (5,067 files): glues the boxes of the pieces together to larger boxes (`boxClosed_split..`).
- The other 320 files: definitions of the charts, the regions that the boxes cover, the bridge from the numbers to the equations, and the conclusions.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/<path of the module>.lean`.

Nearly all digits of a tree are start values: at every leaf an approximate cube root z of a number Q3 that belongs to the chart, and 1 / (3 z^2), each with some 40 bits for its two parts. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers; `program/trees.py` walks through a tree and writes its digits. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (14,405 of 141,779,749) that differ from the computed ones, all of them by one unit in the last place. 16 files of the charts `G1CRob` and `G1CQoa` have trees of charts whose program is not in this folder; these trees stand in the text as they are.

`data/tables/`: 186 tables, 70 MB in all (the texts themselves take 1.4 GB when packed, 3.9 GB plain). `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 42,742 texts were written from these tables and compared with ours by SHA-256: every one is the same byte for byte, but for one line in 52 of them (below).

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; in 81 files names are left out of other comments too; nothing else is changed but the time limit in 52 files (below). Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module with a changed comment the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled; the comparison above was made with the old comments in their place, and all sums were taken once more after the change. In fourteen files (`names/definitions-with-another-comment.txt.xz`) a comment that Lean stores is neutral too, so their compiled files differ in that comment.

**Time limit.** For 52 files `G4HCL.G0KCAoqK.M..` the list of the Lean sources has an older text, with the line `set_option maxHeartbeats 400000`; Lean stops there. They were compiled with the limit 0, and this folder writes them so (the same line as in nine other files of the chart); nothing else in them is changed. `data/time_limit.tsv` has the 52 names with both sums.

## Where the trees come from

They were searched by a program that cuts a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only; about a second for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in less than a minute. Lean 4.35.0, Mathlib at commit 56a005855ea1. The option `Elab.async false` stands in the texts themselves where it is needed. No file reads a data file or starts a program while it compiles.
