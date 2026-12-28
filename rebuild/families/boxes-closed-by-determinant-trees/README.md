# Boxes closed by determinant trees

36,510 Lean files of two families. `WSPSDet9.*` (17,526 files) stand below the modules `WSPSDet9.Row5W1V1`, `R5Gaps63DischargeV1` and `P3A1R1.Row1V8`; `WSPSDet8R015.*` (18,984 files) below `WSPSDet8R015.ProofR021kW1V1` and its neighbours.

## What the files say

Four points in the plane, two of them at 0 and 1, the others at (x3, y3) and (x4, y4). A box is a product of four intervals for x3, y3, x4, y4, with ends in units of 2^-30 in the first family and of 2^-24 in the second.

`WSPSDet9`:

* `R<row>_<i>_<j>_<k>_<l>` (61 files), theorem `boxKillPure_..`: `BoxKillPure row i j k l`. For x3 in [i/32, (i+1)/32], y3 in [j/32, (j+1)/32], x4 in [k/32, (k+1)/32], y4 in [-7/8 + l/32, -7/8 + (l+1)/32], inside the domain of the chart and with y3 and y4 not both 0, and for the signs of the pairs in the given row of a table, the statement `SPSChartDet` on a light pair holds.
* `.._B<number>` and `.._M<number>` (14,818 files): some boxes of such a piece, each with a tree. The theorems `checkDet8Tree row box tree = true` (`B`) and `BoxOK row box` (`M`: there is such a tree) are evaluated by the kernel.
* `.._G<number>`, `.._Glue` (2,646 files): these boxes are put together along the cuts to the box of the piece. `Tm4SoundV1` is a file of the library that carries the name of the family.

`WSPSDet8R015`:

* `Data..S<number>` without `RestCells` (15,050 files): theorems `Exists fun t => checkDet8Tree row box t = true` or the same with `checkDomTree`, a test with one more kind of leaf; the command `kdom` states the same and gives the tree as a list of steps.
* `DataRow2RestCells..S<number>` (3,663 files): the same for boxes of three parameters x3, x4, u and the test `checkColTree`.
* the 271 others put such boxes together or draw the conclusion for them.

A tree cuts a box in the middle of a side, or shrinks it to the part where a certain determinant of the distances can vanish, until every part passes one of seven tests (eight in `checkDomTree`); the hardest one asks that an 8 x 8 matrix can be inverted for all points of the box. The witnesses of the tests are linear forms with an error bound, whole numbers in the units named above.

## How the texts are made

`bash make.sh MODULE OUT` writes `OUT/<path of the module>.lean`.

Nearly all digits are witnesses, and they follow from the box and from a few choices: which test, which mass the others are compared with, which combinations of signs are left, in which order the points are taken. `data/tables/` holds the texts with marks in the place of the trees and of the shrunken boxes, and for each tree a short code with these choices; `program/det_text.py` explains the code and prints the texts, `program/witness.py` computes the numbers. 366 tables, 34 MB in all, for 13 GB of texts (some 2.9 GB packed). `data/index.tsv`: first and last module of every table. The files `DataRow2RestCells..` and those that only put boxes together have few numbers; they stand in the tables as they are.

A witness is found in double precision and rounded; its error bound is computed exactly. The order of the operations is fixed (it differs a little between the two families), and square root and absolute value of complex numbers are written out (`program/plain_numbers.py`, with the notices of the libraries that they follow; the two functions after the GNU C Library stand in `program/from_glibc.py` under its licence, LGPL-2.1-or-later).

## Does the same text come out?

Yes. All 36,510 texts were written from these tables by this program, with the Python of a plain Debian 13 (3.13.5), and compared with ours by SHA-256: every one is the same byte for byte. The program holds every text against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

## Where the trees come from

A search tried the tests on a box and cut it where none passed. That search is not part of this folder.

## Versions and time

Python 3.8 or later with its standard library. From .1 seconds for a small file to one second for the largest; `python3 -I -B program/det_text.py --table K OUT` writes the files of a table, all files take two to three processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1. The option `Elab.async false` stands in the texts themselves where it was used. The files read nothing but their imports and start no program.
