# Boxes closed by coded trees, the Pi charts

11,236 Lean files of three families: `GbPiLo7..` (8,770), `GbPi6..` (1,787) and `GbPi17..` (679). They stand below the closing file `CaseIpB2SliceFinalTop_v14`. The folder `boxes-closed-by-coded-trees-further-charts` has the same kind of files for other charts, and the program is the same.

## What a file says

Each file closes one box of one chart. A box has eight ends, two for each of four real parameters (A1, s and the two parts of a complex number Pi), as integers in units of 2^-40. The families differ in the part of the ground that they cover: A1 from 0 to 1/8 in `GbPiLo7`, from 1/1024 to 1/8 in `GbPi6`, from 1/8 to 1 in `GbPi17`.

- `..Sg_<chart>_<way>`: one box `ROOT`, cut into pieces. A piece is named by its way down from `ROOT`: d halvings, one octal digit for each, 2 axis + half (`pieceClosed_<chart> ROOT d way tree`). The proof stores a tree as one long hexadecimal number: it halves the piece again, and every last part has a certificate. The kernel reads the tree and checks all certificates in one evaluation (`by decide +kernel`). The last theorem glues the pieces together to `BoxClosed_<chart>` for the whole box.
- `..Gl_<chart>_<way>` and `..Cover_<chart>`: boxes of the files `Sg` and `Gl` glued together to a larger one; no trees.

What `BoxClosed_<chart>` gives stands in the theorem `boxClosed_<chart>_sound` of the chart, in another file: at a point of the box with |Pi| <= 1 the equations of the chart have no solution, up to small regions which that theorem names as an assumption (in the `PiLo` charts up to five of them, in the others the points where the number Q3 below is very small).

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`.

Nearly all digits of a tree are start values: at every leaf an approximate cube root z of a number Q3 that belongs to the chart, and 1 / (3 z^2), each with some 40 bits for its two parts. They need not be stored. Q3 at the middle of a box follows from the box by a short program (`data/programs.json`; the same table as in the other folder, not all of its programs are used here), in the same steps and with the same roundings as in the test itself, and the start value is its cube root, or the root found one level higher. `program/whole_numbers.py` computes them with whole numbers; `program/trees.py` walks through a tree and writes its digits. So the tables hold the shape of the trees (tags, axes, kinds of the leaves, a few whole numbers), the texts with `@T@` in the place of every tree, and the few start values (254 of 44,106,959) that differ from the computed ones.

`data/tables/`: 66 tables, 16 MB in all, for 863,631 trees; the texts themselves take 861 MB plain. `data/index.tsv`: first and last module of every table. A table is an .xz file: one line of JSON (names, chart and counts of every file, the other start values), a line of tags, a line of axes, a line of kinds, a line of whole numbers, then the texts one behind the other with a line `@@@` between them. `program/encode_texts.py` is the way from texts to a table.

## Does the same text come out?

Yes, on every machine: nothing is searched, no numerical library is used, and floating point numbers only where every step is one plain operation in double precision with its own rounding. All 11,236 texts were written from the tables and compared with the list of the Lean sources by SHA-256: every one was the same byte for byte.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it. After that comparison the comment was made neutral, with the same number of lines; nothing else was changed. Lean does not store a plain comment, so the compiled file is the same. All texts were then written once more by this folder as it stands, and `data/new_sums.tsv.xz` has for every module the SHA-256 of the listed text and the SHA-256 of the text as this folder writes it.

## Where the trees come from

They were searched by a program that cuts a box along one of the four axes until a test excludes it. That search is not part of this folder.

## Versions and time

Python 3.8 or later, standard library only (tried with 3.13.5 and 3.14.4); a few seconds for one file, `python3 -I -B program/write_text.py --table K OUT` writes all files of a table in about a minute. The option `Elab.async false` stands in the texts of the `Sg` files. The files read nothing but the modules they import, and start no program.
