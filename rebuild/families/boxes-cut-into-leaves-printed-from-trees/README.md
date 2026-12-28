# Boxes cut into leaves, for 192 cases of signs, printed from their trees

A program that writes 119,521 Lean files, the packages `C167FN` and `Race3a`: `bash make.sh MODULE OUT`. In 99,741 of them all long rows of numbers are computed from a tree; the others are printed from the tables as they are.

## What the files say

Nearly all of them belong to one calculation. The variables are three numbers of a chart near a place where one mass is small, and there are 192 cases of signs.

* **Boxes** (`TTRZC..`, 99,741 files): some boxes of the three variables. Each box is cut into leaves; the kernel runs a fixed calculation with intervals on every leaf (`by decide +kernel`). It follows that on the whole box one of a few alternatives holds, for instance that a linear system of six equations has only the zero solution.
* **Programs** (`TTRP2C..`, `TTRAC..`, `TTRS5C..`, `TTRM5C..`, `TTRWC..`, `TTRXQC..` and their forms with `R` and `O` for two other charts, 11,892 files): for one case the fixed calculation, what each of its steps means at a true solution, and the bridge from its answer to the statement.
* **Trees** (`TTRSASa..`, `TTRTK..`, `TTRTR..`, `TTRTW..`, 2,368 files): a tree of such boxes covers one region of a case.
* **Unions** (`TTRE4V6..`, `TTRCore5..`, `TTRE4UnionG..`, 2,037 files): the trees of a case, and at last of all cases, put together.
* `Race3a` (965 files) holds the same kinds of files for one smaller block of cases.

The second part, `C167FN.C57S` (2,480 files), belongs to a curve of special solutions with two parameters: `D..` is a record of numbers on one interval, `T..`, `V..`, `Z..`, `S..` are the tests of the kernel on it, `Cov` says what they give on the interval. 38 single files are definitions, steps and closing theorems.

`MAP.tsv` has one line for each kind, `names/` the exact list for each line. 1,518 more files of the two packages, which many files import, belong to the library.

## How a box file is written

The Lean text holds, for every box, one large whole number. Its hexadecimal digits, the lowest first, are the tree of the box in the order in which one walks through it: `0`, `1` or `2` means: halve along this variable, first the lower half, then the upper one; `3` or more means: a leaf, and digit - 3 is the table index with which the calculation runs there. In Lean the function `L6E11.TTRLS.leavesTL` reads the same number.

From this number and the six bounds of the box `program/trees.py` computes everything that is long in the file: the list of the leaves (`L_0`), one theorem for each leaf (`lf_0_0`, `lf_0_1`, ..) and the chain that puts them together (`all_0`); some files hold several boxes. All box files together have 82,410,253 leaves in 686,522 trees. What is left of a text, some three thousand letters for a box, is almost the same in all files of one case; it stands in the tables too.

The trees were found by a search that is not part of this folder: a box on which the calculation does not pass with any table index is halved. The proof does not use the search; the kernel runs the calculation on every leaf again, and another tree would serve as well.

## The files of this folder

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them. Every text is compared with its SHA-256 before the program ends.
* `program/trees.py`: the tree and its rows. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`, and read nothing outside this folder.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 1,024 texts, one `zstd` frame each.
* `data/new_sums.tsv.zst`: see the end.

The texts are 43 GB long, the tables 92 MB. One text takes about a second, because its block is unpacked; all of them take about half an hour on one processor.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## Comments

117,201 files have a neutral head: words in a comment that only said who wrote the file are left out. Nothing else is changed, and the number of lines is the same. Lean does not keep these comments, so the compiled file is the one of the proof; only in eight files (`C167FN.C57SLPV1`, `C57StdV1`, `W5Cell54V1` to `W5Cell58V1`, `W5FinalV1`) it is a comment that Lean keeps, and there a compiled file differs from ours in this comment and in nothing else. `data/new_sums.tsv.zst` names these files, with the SHA-256 of the text of the proof and of the text written here. The other 2,320 files are byte for byte the texts of the proof.

All 119,521 texts were written out of these tables and compared with the texts from which they were made: all of them the same, up to the neutral heads.
