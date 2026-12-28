# Boxes closed by coded trees, charts X1

67,457 Lean files `X1CertP_<chart>_<unit>_<number>`. They stand below the closing file `CaseIpB2SliceFinalTop_v14`; the 418 files `X1CertU_..` put the boxes of one unit together and draw the conclusion.

## What a file says

Each file closes some 40 to 130 boxes of one chart. The statement `BoxClosed_<chart>` names the eight ends of a box, two for each of four real parameters, as integers in units of 2^-40. The proof stores a tree as one long hexadecimal number: it halves the box, and every last part has a certificate. The kernel reads the tree and checks all certificates in one evaluation (`by decide +kernel`). What a closed box gives stands in the theorem `boxClosed_<chart>_sound` of its chart, in another file (with `Sound` in its name where the imported file has `Defs`): the equations of the chart have no solution at a point of the box for which the complex coordinate, whose real and imaginary part are the last two of the four parameters, lies in a disc of stated radius around 0.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`.

Nearly all digits of a tree are start values: at every leaf an approximate cube root z of a number Q3 that belongs to the chart, and 1 / (3 z^2), each with some 40 bits for its two parts. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`, four charts, 14 or 15 steps), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers; `program/trees.py` walks through a tree and writes its digits. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (349,713 of 194,915,279) that differ from the computed ones, all of them by one unit in the last place.

`data/tables/`: 270 tables of 250 files, 136 MB in all (2 KB a file; the texts themselves take 2.1 GB when packed, 11.7 GB plain). `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 67,457 texts were written from these tables and compared with ours by SHA-256: every one is the same byte for byte.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled; the comparison above was made with the old comments in their place, and all sums were taken once more after the change.

## Where the trees come from

They were searched by a program that cuts a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only; about .15 seconds for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in less than a minute. Lean 4.35.0, Mathlib at commit 56a005855ea1. The option `Elab.async false` stands in the texts themselves. The files read nothing but the imported module with the definitions of their chart, and start no program.
