# Slices: boxes of four parameters, by coded trees

48,767 Lean files of the package `P1CLS1H`; 24 more files of the package, general theorems and definitions, are in the library. They stand below the closing file `CaseIpB2SliceFinalTop_v14`.

## What a file says

One part of the proof runs over two real numbers `sg` and `s` and a complex number `p`; the other quantities of a chart are functions of these, up to the choice of a cube root. So the ground of a chart is a region of four real parameters: `sg`, `s`, and the real and the imaginary part of `p`. All numbers are integers in units of 2^-40.

* `P1CLS1H.GB.<chart>K.M<unit>P<part>`: pieces of a unit. Each theorem `q<unit>_<piece>` names a box and a tree, written as one large number, and the kernel evaluates the test (`by decide +kernel`): the tree cuts the box, and every last part is excluded by an interval test;
* `P1CLS1H.GB.<chart>K.M<unit>` (and `..B<n>`): the unit put together from its pieces, along the cuts above them (`units_<unit>`);
* the other files: `<chart>Defs` with the test of one box, `<chart>Sound`: if the test of a tree gives `true`, the equations of this chart have no solution at a point of the box that meets the conditions of its theorem `boxClosed_GB<chart>_sound`: `p` (in some charts another complex coordinate in its place) lies in a disc of stated radius around 0, and further conditions of the chart hold (most of them say where it is used); `<chart>Split`, `<chart>Grid2`: two halves give the whole, and the list of the large boxes; the regions that the units cover, and the joins of the charts.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/P1CLS1H/...lean`.

Four fifths of the digits of a tree are start values: at every leaf an approximate cube root of a number Q3 that belongs to the chart, with some 40 bits for each part. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`, four charts, some 50 steps), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers only; `program/trees.py` walks through a tree and writes its digits. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (3,967 of 466,967,381) that differ from the computed ones, most of them by one unit in the last place.

`data/tables/`: 196 tables of 250 files, 130 MB in all (2.7 KB a file; the texts themselves take 3.4 GB when packed, 12.8 GB plain). `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 48,767 texts were written from these tables and compared with ours by SHA-256: every one is the same byte for byte.

**Neutral head.** The first lines of most texts as they were compiled are a plain comment `/- .. -/` that names the program that wrote it and folders of ours. In this folder such comments are neutral, with the same number of lines; in nine files words are left out of other comments too; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for the 48,625 modules concerned the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled; the comparison above was made with the old comments in their place, and all sums were taken once more after the change. In eight files (`names/charts-with-another-comment.xz`) a few words were taken out of a comment that Lean does store, `/-! .. -/`: `P1CLS1H.CAoXTDefs`, `P1CLS1H.CF3SDefs`, `P1CLS1H.CF3YSDefs`, `P1CLS1H.CplxUnionFullC`, `P1CLS1H.FinalMine4Z`, `P1CLS1H.FinalMine4ZC`, `P1CLS1H.FinalMine7`, `P1CLS1H.PartCEA`. Their compiled files carry the shorter comment; every definition and theorem is the same.

## Where the trees come from

They were searched by a program that cuts a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only; about .3 seconds for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in less than a minute. Lean 4.35.0, Mathlib at commit 56a005855ea1. The piece and unit files set `Elab.async` to false themselves; with which options of the command line the other files were compiled was not collected: the question mark in `MAP.tsv`. The files read nothing but their imports and start no program.
