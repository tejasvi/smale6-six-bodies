# Pieces along a circle in nine cells

This folder writes 59,107 Lean files again: all modules `FAH1.F5C50.*` to `FAH1.F5C58.*`, some 15 GB of text, out of a table of 226 KB.

## What the files say

Cell c, for c = 0 to 8, is the window from 23/16 + c/16 to 23/16 + (c + 1)/16 of a real number xi. A cell is cut into bases, 308 in all: a base is a box in two real numbers u and xi and a complex number omega, and with it goes the circle |w2| = R'. The circle is cut into 16 arcs, and arc times box is split again and again until a test succeeds on every part. 2,755,687 parts came out, up to 140,991 in one base. The kinds of files of a base `T<45 + cell>i<i>j<j>`:

* `DR<g>`: definitions only. The numbers of up to 3,200 parts: the box, a zero of four equations at its middle with the derivatives, the inverse of a matrix and the inverse of that, radii, and eight rows of five numbers (a complex factor, and the middle and half the side of a square), all packed into one whole number for each part.
* `C<c>`: for each of up to 50 parts the theorem `f5PieceOK r = true`; the kernel computes the test on the numbers.
* `D`: definitions only. The list of all records, the 16 trees of splits, the radius `Rp`, the eight rows `K`.
* `B`: `fBaseTreeOK2`, the leaves of the trees are the boxes of the records, or boxes that a simple inequality leaves out; `fRadOK`, the radius is large enough; `fSheetOK`, every record ends with the rows `K`, and their squares lie inside of the circle. In 88 large bases B is put together from the files `PC<k>` (parts of the trees) and `SH<g>` (the rows).
* `A`: these facts for the whole base in one theorem `f_ok`.

What follows from them for a cell stands in other files (`FAH1.G5<cell>.Final`), which this folder does not write.

## How to call it

    bash make.sh FAH1.F5C52.T47i0j0DR0 OUT

writes `OUT/FAH1/F5C52/T47i0j0DR0.lean`. Without the last part, `FAH1.F5C52.T47i0j0`, all files of that base are written. A file `DR` with 3,200 parts takes ten to thirty seconds of processor time, spread over up to 16 processors; every other file is there within a few seconds. The whole family took 4 processor hours. Needed: Python 3.8 or later without any package, and zstd. `PYTHON` names another Python.

## Data

* `data/trees.tsv.zst`: one line for each base: cell, i, j, the largest part of a tree that is tested at once (- : the tree in one piece), the option maxRecDepth of file D, the 40 numbers of the rows `K`, and the 16 trees, one letter for each node. The trees and the rows were found by a search that is not in this folder. Everything else, all numbers of all records, is computed from the box that a path in the tree leads to.

## Does it repeat to the byte

Yes. Every one of the 59,107 files was written by this program and has the listed SHA-256.

The numbers come out of ordinary double arithmetic, so their last digits have to be those of the first run. Nothing hangs on the processor's vector units, on a matrix library or on the C library: the one function that did, the square root of a complex number, is written out, in `program/records.py` after Python's own source and, for the length |x + y i| that it uses, in `program/length_after_glibc.py` after a file of the GNU C Library (LGPL-2.1-or-later), which says what was taken from there and what was changed. All 59,107 files were written with Python 3.13.5 on AMD processors (Debian 13), one whole cell, 1,763 files, also on an Intel processor, single files with Python 3.14.4 and a newer C library, always with the same bytes. Processors of another kind than x86-64 were not tried.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules.
