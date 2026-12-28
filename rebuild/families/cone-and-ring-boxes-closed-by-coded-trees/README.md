# Cone and ring boxes closed by coded trees

10,003 Lean files `G2CertK_<chart>_<unit>_<number>`. They stand below the closing file `CaseIpB2SliceFinalTop_v14`.

| chart | files |
|---|---|
| `G2ConeRNMS1` | 1,656 |
| `G2ConeRPLS1` | 803 |
| `G2MRNMR1` | 1,274 |
| `G2MRNMS1` | 2,422 |
| `G2MRNMSZ1` | 2 |
| `G2MRPLR1` | 2,048 |
| `G2MRPLS1` | 1,711 |
| `G2MRPLSX201` | 84 |
| `G2MRPLSZ1` | 3 |

## What a file says

Each file closes some boxes of one chart, 2 to 2,170 of them, and puts them together to larger ones. The statement `BoxClosed_<chart>` has the eight ends of a box, two for each of four real parameters, as integers in units of 2^-40, and says: there is a tree for which the test of the chart answers yes on this box. The proof gives the tree as one long hexadecimal number: it halves the box, and every last part has a certificate. The kernel reads the tree and checks all certificates in one evaluation (`by decide +kernel`). What a closed box gives is a theorem about the test: no solution of the system of the chart lies in it that meets the conditions of that theorem (a bound for the complex coordinate, in some charts more); it stands in other files.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`.

Nearly all digits of a tree are start values: at every leaf an approximate cube root z of a number Q3 that belongs to the chart, and 1 / (3 z^2), each with some 40 bits for its two parts. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`, four of them, 12 to 18 steps, for the charts of the table), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers; `program/trees.py` walks through a tree and writes its digits. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (1,313,841 of 123,938,630) that differ from the computed ones, all of them by one unit in the last place.

`data/tables/`: 313 tables of 32 files, 288 MB in all (the texts themselves take 3 GB when packed, 13.7 GB plain; 11,665,365 trees). `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 10,003 texts were written from these tables and compared with ours by SHA-256: every one is the same byte for byte.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled; the comparison above was made with the old comments in their place, and all sums were taken once more after the change.

## Where the trees come from

They were searched by a program that cuts a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only; .1 to .3 seconds for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in some ten seconds. Lean 4.35.0, Mathlib at commit 56a005855ea1. The options `Elab.async false` and `maxRecDepth 100000` stand in the texts themselves. The files read nothing but the imported module with the definitions of their chart, and start no program.
