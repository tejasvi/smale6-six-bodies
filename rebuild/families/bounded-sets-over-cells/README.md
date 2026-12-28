# Bounded sets of solutions over cells

`program/write_cell.py` writes the 90,505 Lean files `E5PFB.*`, `E5PFC.*`, `E5PFD.*` and `E5PFF.*` to `E5PFJ.*` out of `data/cells.tsv`. This table holds for each of 2,960 cells its four bounds, for some families a square, and its cover; all other numbers follow from them. Every text comes out with the SHA-256 of the list of the Lean sources.

`bash make.sh MODULE OUT` writes one file, `bash make.sh ALL OUT [LANES]` writes all of them.

## What a file says

A cell is a rectangle in the two real parameters x2 and x3; its bounds are whole numbers over 2^80. Theorem `bdd` of `<family>.<cell>`: for every piece of the kind `E5` and every point of the cell, the solutions of the equations in seven complex unknowns that lie in the piece form a bounded set. In the families D to J this is said for the pieces whose square for the unknown W3 is the one in the table.

* `<family>.<cell>_D<number>`: some boxes out of the cover of the cell, for each box its numbers and the tests, which the kernel evaluates (theorems `P<i>`).
* `<family>.<cell>`: the tree of halvings, `cover`, and `bdd`.

If solutions went to infinity over a box, their limit would solve a smaller system, which is solved in closed form once two signs are chosen. Each box is closed in one of these ways:

* `excl`: for all four choices of signs a remainder is not zero, so there is no limit;
* `excl3` (from family D on `excl4`): one choice of signs is enclosed tightly and its remainder is not zero there, the three others are excluded;
* `out4`: the same, but the enclosed solution lies outside the square of the piece;
* `none5`: all four choices are excluded, with the roots of one enclosure;
* `wall3` (`wall4`): the remainder of the enclosed choice may be zero; then a contraction for a double root gives a radius beyond which the piece holds no solution over the box;
* `wallS`: the same with the contraction in coordinates scaled by x3 - x2; `trip`: with a contraction round a triple root;
* `wall` (family B): the limits lie in a small inner box, the smaller system has one solution there, and the contraction for the double root follows.

A choice of signs is excluded when its remainder is not zero, from family D on also when its solution lies outside the square of the piece.

## How the numbers come about

`program/leaves.py` takes the four bounds of a box. The solution at the middle comes from the closed form and three steps of Newton; then slopes in the parameters and an approximate inverse of the derivative (20 x 20 real numbers). The rest is whole-number arithmetic (`program/exact.py`): radii that grow until the image of the box lies inside it, the inverse of the inverse, the other choices of signs, and for the contractions a second approximate inverse with weights and remainders. `data/steps.json` holds the equations of the contractions as lists of steps.

The last digits are those of numpy 2.5.3 on a processor with AVX-512, where the files were made. `program/linear.py` and `program/doubles.py` write out the same order of additions and roundings, so the program needs only Python and gives these digits on every machine.

## The covers

A letter for each part, in prefix order: `x` or `y` = the box is halved in x2 or x3; the other letters are the ways above, most of them with the choice of signs that is enclosed (list at the head of `program/numbers_of_a_leaf.py`). The covers were found by a search that halves a box until one of the ways holds. `bash make.sh COVER <family>.<cell>` runs it again. It gave the covers of 2,944 cells as they stand in the table. Ten covers (the five of family G, `E5PFI.W2_c8320_B06`, `E5PFJ.W2_c9221_B00` to `_B03`) were put together out of parts with a search for each part, so the search over the whole cell gives another one there. For six large cells (`E5PFF.W2_c9236_B01`, `_B02`, `E5PFJ.W2_c9222_B00`, `_B01`, `E5PFJ.W2_c9223_B00`, `_B01`) it was not run to its end.

The covers have 805,325 boxes; 95,885 of them, all in family B, are closed by `excl`.

## What repeats

All 90,505 files were written by this folder and compared with the list of the Lean sources: every one has the SHA-256 of the list (12.4 GB). 160 of them, drawn by lot, were written once more with the fused and the vector instructions of the processor switched off in the C library: the same.

## Head comments

The comment `/-! .. -/` at the head of a file names its maker and the program that first wrote it. It is stored in the compiled file, so it stays as it is (`program/head_part.txt`, `program/head_cell.txt`).

## Versions, time, options

Python 3.9 or newer, nothing but its standard library; from 3.13 on it is faster. A box takes about .02 seconds, a file about .2 seconds, all files together some five processor hours. Lean 4.35.0; one file at a time with `-j1`; every file sets `Elab.async` to false itself. While Lean compiles such a file it reads nothing but its imports.
