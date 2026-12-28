# Pieces and tubes in nine cells of the row below

This folder writes 39,810 Lean files again, some 3.1 GB of text, out of three tables of 2.8 MB together: all modules `SlotA1.F5C40.*`, `SlotA1.F5P1.*` and `SlotA1.F5C42.*` to `SlotA1.F5C48.*` (pieces along a circle), `SlotA1.K4C40.*`, `SlotA1.K4P1.*`, `SlotA1.K4P2.*` and `SlotA1.K4C42.*` to `SlotA1.K4C48.*` (tubes), and `SlotA1.K4H.*` (tubes over boxes that are left open).

## What the files say

Two real numbers u and xi and a complex number omega are given. Cell c, for c = 0 to 8, is the window of u from 1/4 to 5/16 and of xi from 23/16 + c/16 to 23/16 + (c + 1)/16. (The folder `pieces-along-a-circle-in-nine-cells` belongs to the row above it, u from 5/16 to 3/8.) A base is a cell together with one unit square of omega: real part from i - k to i + 1 - k, imaginary part from j - k to j + 1 - k, with k = 4 in cell 0 and k = 3 in the others. Files are there for 308 bases; on each of the other 44 the inequality 4 |omega|^2 xi^2 > 81 holds everywhere.

**Pieces**, `T<36 + c>i<i>j<j>`. With a base goes the circle |w2| = R' of a further complex number w2. The circle is cut into 16 arcs, and arc times base is split again and again until a test succeeds on every part. 153,105 parts came out, up to 2,002 in one base.

* `D`: definitions only. The numbers of all parts of the base, packed into one whole number for each: the box, a zero of four equations at its middle with the derivatives, the inverse of a matrix and the inverse of that, radii, and eight rows of five numbers (a complex factor, and the middle and half the side of a square); then the 16 trees of splits, the radius `Rp`, the eight rows `K`.
* `C<c>`: for each of up to ten parts the theorem `f5PieceOK r = true`; the kernel computes the test on the numbers.
* `B`: `fBaseTreeOK`, the leaves of the trees are the boxes of the records; `fRadOK`, the radius is large enough; `fSheetOK`, every record ends with the rows `K`, and their squares lie inside of the circle.
* `A`: these facts for the whole base in one theorem `f_ok`.

**Tubes**, `T<36 + c>b<number of the base><three signs, p for + and m for ->`. For each of the eight choices of three signs there are five equations with w2 as one of the unknowns, and a square `Tb`, the one in the rows `K` of the base. The base is split until every part is settled in one of three ways: a record passes the test `tbLeafOKP3` (340,389 parts); 4 |omega|^2 xi^2 > 81 on the whole part (12,340 parts); or, for the signs +++ only, the part is small and stays open (8,394 parts). There are 2,464 such trees with up to 6,286 tubes.

* `D`: definitions only. The numbers of the tubes, packed as above (the box, a zero of the five equations at its middle with the derivatives, two inverse matrices, radii, the last test with its numbers, the square `Tb`), the tree `T`, the square `Tb`.
* `C<c>`: for each of up to twenty tubes the theorem `tbLeafOKP3 r = true`; the kernel computes the test: for every point of the box there is exactly one zero in the tube, w2 stays in `Tb`, four numbers have a positive real part, and the last test excludes the box.
* `A`: the kernel computes the tree test `ftree4B`, and the theorem `cover` says what the tree gives for every point of the base.

**Open parts**, `K4H.HT..`. For 18 trees the same numbers for the 8,394 parts that stayed open, without a last test (`D`, `C<c>` with `tbHoleOKP3`), and the theorem `holes_z`: over every open part there is a zero with w2 in `Tb` (`A`).

In most files `C` (272 bases, 2,252 trees, 18 sets of open parts) the kernel computes a twin of the test that it can work out faster; the modules `SPSP4.SlotKV1` and `SPSP4.SlotHoleKV1` prove that both are equal.

What follows from all this for a cell stands in other files (`SlotA1.G40.*` to `SlotA1.G48.*`, and `SlotA1.Row4Top` for the row), which this folder does not write.

## How to call it

    bash make.sh SlotA1.K4C42.T38b00pppD OUT

writes `OUT/SlotA1/K4C42/T38b00pppD.lean`. Without the last part, `SlotA1.K4C42.T38b00ppp` or `SlotA1.F5C42.T38i0j0`, all files of that tree or base are written. The largest files `D` take one to two minutes of processor time, spread over up to 16 processors; every other file is there within a few seconds. The whole family took 1.8 processor hours. Needed: Python 3.8 or later without any package. `PYTHON` names another Python.

## Data

* `data/circles.xz`: one line for each base: package, cell, i, j, whether the twin of the test is computed (k) or the test itself (-), the 40 numbers of the rows `K`, and the 16 trees, one letter for each node.
* `data/tubes.xz`: one line for each tree of tubes: package, 36 + cell, number of the base, number of the signs, the same mark, the square, the tree, one letter for the last test of every tube, and the numbers of these tests.
* `data/holes.tsv`: which trees have files for their open parts.

The trees, the rows, the squares and the last tests were found by a search that is not in this folder. Everything else, all other numbers of all records, is computed from the box that a path in the tree leads to.

## Does it repeat to the byte

Yes. Every one of the 39,810 files was written by this program and has the listed SHA-256.

The numbers come out of ordinary double arithmetic, so their last digits have to be those of the first run. Nothing hangs on the processor's vector units, on a matrix library or on the C library: the one function that did, the square root of a complex number, is written out, in `program/records.py` after Python's own source and, for the length |x + y i| that it uses, in `program/length_after_glibc.py` after a file of the GNU C Library (LGPL-2.1-or-later), which says what was taken from there and what was changed. All 39,810 files were written with Python 3.13.5 on an Intel processor (Debian 13), 2,344 files of all kinds, drawn by lot, also on an AMD processor, and the files in `samples/` with Python 3.14.4 and a newer C library, always with the same bytes. Processors of another kind than x86-64 were not tried.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules.
