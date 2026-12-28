# Boxes closed by coded trees, remaining charts

68,636 Lean files of eight groups. They stand below the closing file `CaseIpB2SliceFinalTop_v14`. The folders `boxes-closed-by-coded-trees`, `boxes-closed-by-coded-trees-further-charts`, `boxes-closed-by-coded-trees-corner-charts` and `slices-four-parameters-coded-trees` have the same kind of files for other charts.

| names | files | how the trees stand in the text |
|---|---|---|
| `T39WCQ_..` | 18,459 | a number, `decodeTree`, groups of 7 bits |
| `GB2H2DQ..k_..`, `GB2H2CQ..k_..`, `GB2H2CQ.._..`, `GB2H2DQe_..` | 15,903 | the same |
| `GbSl.._..` | 341 | a number, bit by bit; pieces named by their way down from one box |
| `GbBUH2..` | 2,210 | the same |
| `GBC2H2...` | 4,015 | a number, bit by bit |
| `G4HCZ...` | 13,732 | a number, bit by bit, two programs of tests in one tree |
| `G4HCs...` | 3,594 | the same |
| `CaseIpB2SliceCFoldIP3Pipk.._..`, `CaseIpB2SliceCFoldSP1Pspk.._..` | 10,382 | written out as Lean terms |

## What a file says

Each file closes boxes of one chart. A box has eight ends, two for each of four real parameters, as integers in units of 2^-40 (`BoxClosed.._<chart> <eight ends>`). The proof holds a tree: it halves the box, and every last part has a certificate. The kernel checks all certificates of a tree in one evaluation (`by decide +kernel`). What a closed box gives stands in the theorem `boxClosed..<chart>.._sound` of its chart, for `G4HCZ`, `G4HCs` and `GBC2H2` among these files, for the others in another file: the equations of the chart have no solution at a point of the box that meets the conditions of that theorem: the complex coordinate, whose real and imaginary part are the last two of the four parameters, lies in a disc of stated radius around 0, and every chart here has a further condition, for example that a certain number of the chart is not 0 or not very small, that one more equation holds, or an inequality that says where the chart is used. Many files also join their boxes to larger ones (`boxClosed.._split..`), and some files of `G4HCZ`, `G4HCs` and `GBC2H2` hold only such joins, definitions of a chart, or the regions that the boxes cover.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/<path of the module>.lean`.

Nearly all digits of a tree are start values: at every leaf an approximate cube root z of a number Q3 that belongs to the chart, and 1 / (3 z^2), each with some 40 bits for its two parts. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`, 141 programs; a chart is found by trying them), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers; `program/trees.py` walks through a tree and writes it, in one of four layouts. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (228,033 of 220,666,897) that differ from the computed ones, most of them by one unit in the last place. For 21,552 trees of `GbSlQ4_..` and 8,207 trees of four charts of `G4HCs` this folder has no program of the chart; they stand in the texts as they are, and so do the parts of trees that some files of `G4HCZ` hold inside other terms.

`data/tables/`: 404 tables, 155 MB in all (the texts themselves take 3.1 GB when packed, 15.6 GB plain). `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 68,636 texts were written from these tables and compared with ours by SHA-256: every one is the same byte for byte.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; in 920 files names are left out of other comments too; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module with a changed comment the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled, and for the 252 modules without a change the same sum twice; the comparison above was made with the old comments in their place, and all sums were taken once more after the change. In ten files (`names/files-with-another-comment.txt.xz`) a comment that Lean stores is neutral too, so their compiled files differ in that comment.

## Where the trees come from

They were searched by programs that cut a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only; a few seconds for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in about a minute. Lean 4.35.0, Mathlib at commit 56a005855ea1. The option `Elab.async false` stands in the texts themselves where it is needed. No file reads a data file or starts a program while it compiles.
