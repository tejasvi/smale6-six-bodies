# Trees of boxes over the heavy slices

353,065 Lean files, the modules `G7HT_<tag>_h<number>`, `G7HT_<tag>_u<number>`, `G7HT_<tag>_u<number>c<number>` and `G7HT_<tag>_top`, written by one small program out of tables of 158 MB. As texts they have some 37 GB.

    bash make.sh G7HT_h2Ph9b_h18049 OUT

writes `OUT/G7HT_h2Ph9b_h18049.lean`. Python 3 is enough, nothing is read from outside of this folder.

## What a file says

A chart of the slice describes its points by four numbers; a box is given by eight whole numbers, two for each of the four. The test of the chart (`checkTreeP_..` or `checkTree_..`, defined with the chart) goes down a tree over such a box. A node halves the box in one direction (`split`), or opens the three branches of a root, which differ by third roots of unity (`branch3`), or follows the chosen branch into the smaller box (`stepQ`); at the leaves stand small tests. The tree is part of the theorem; the small ones are written as one whole number that `decodeTree` unpacks.

* `_h<number>`: the kernel evaluates the test on boxes with small trees and gets the answer yes (`pc..`), and the side conditions of the larger trees (`cg..`, `cc..`, `cr..`). Several statements over the same box stand in one conjunction (`gd..`), which is evaluated once.
* `_u<number>`, `_u<number>c<number>`: the joins. A lemma of the chart puts the answers of the parts together to the answer for the larger tree (`gl..`, `tr..`), up to the box of the unit.
* `_top`: the last join and theorem `root_<tag>`: `BoxClosed_<chart>` of the whole box, that is, there is a tree on which the test answers yes. What a closed box means for the points of the slice is proved in the general modules of the chart.

The trees were searched once; the tables hold what the search found. Lean evaluates every test again.

## How a text is made

A text is cut into pieces: the lines before the first definition, each definition, each theorem, the empty lines, the last lines. A piece is a form, its text with a mark in the place of every number, and the list of its numbers. There are 76,382 forms (`data/forms.xz`). In the tables (`data/<name>.xz`, one line a file) a number is written as the difference to the number at the same place of the last piece with the same form, and every 64th line starts afresh. The conjunctions `gd..` and the proofs that take their parts out (`gAndL`, `gAndR`) are not in the tables: they follow from the statements, and the program puts them together. `program/print_texts.py` says the rest in its first lines.

## Files

* `program/print_texts.py`: the program, some 200 lines.
* `data/tables.tsv`: one line for each of the 194 tables: its name, the number of its texts, the first and the last name in it. `data/<name>.xz`: the tables. `data/forms.xz`: the forms.

## What was compared

All 353,065 texts were written by this program out of these tables, and the SHA-256 of each was held against the list of the texts that Lean had checked: 353,065 are the same, none differs. Every name was also looked up the way the program does it, through `data/tables.tsv`: each one is found in the table that holds it.

Three short ones lie in `samples/`. A larger one to try is `G7HT_h2CRQh3_u11c0` (2.5 MB).

## Time and versions

One file takes half a second, most of it for unpacking its table; `python3 -I -B program/print_texts.py --all SUMS LANES` makes all of them, against a list `module TAB SHA-256`, in about 20 processor minutes. Python 3 with its standard library, no floating point.

## Compiling

Lean 4.35.0 and Mathlib as for the whole proof, `lean -DElab.async=false`; the other options stand in the texts. Lean reads nothing but the imported modules.

## Stored heads

The first comment of every file names makers and programs; it is a plain comment, and it is left as it is, so that the texts have the published sums.
