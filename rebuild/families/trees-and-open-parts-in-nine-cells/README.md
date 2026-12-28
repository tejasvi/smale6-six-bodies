# Trees and open parts in nine cells

This folder writes 8,216 Lean files again, 95 MB of text, out of tables of 122 KB together: all modules `FAH1.T5C50.*` to `FAH1.T5C58.*` (trees), `FAH1.K5H.*` (open parts) and `FAH1.G50.*` to `FAH1.G58.*` (joins).

## What the files say

The cells and bases are those of the folder `pieces-along-a-circle-in-nine-cells`: cell c, for c = 0 to 8, is the window of two real numbers, u from 5/16 to 3/8 and xi from 23/16 + c/16 to 23/16 + (c + 1)/16, and a base is a cell together with one unit square of a complex number omega. For each of the eight choices of three signs there are five equations with five complex unknowns, one of them called w2, and a square `Tb` in the plane of w2.

**Trees**, `T5C5<c>.T<45 + c>b<number of the base><three signs, p for + and m for ->`. The base is split until every part is settled in one of three ways: it is a leaf with a theorem of its own (81,178 parts); 4 |omega|^2 xi^2 > 81 on the whole part (1,099 parts); or, for the signs +++ only, it is small and stays open (8,210 parts). There are 2,464 trees with up to 7,671 leaves.

* `D`: definitions only. The boxes of the leaves, one packed whole number for each, the tree `T`, the square `Tb`.
* `A`: the kernel computes the tree test `ftreeTMB`.
* `L`: the theorem `leaves`: every leaf has the property `TubeFact`. It says that at every point of the box the five equations have a zero with w2 in `Tb` and the right signs, and that one more test excludes this zero. The theorems of the single leaves stand in the files `PTMFahTTMLeaf_t5<c>_b<base>_<signs>_g<number>_v1`, 100 leaves a file; that family is not in this folder.

**Open parts**, `K5H.HT..`. For 20 trees the numbers of a tube over each of the 8,210 parts that stay open (`D`), the theorems `tbHoleOKP3 h<k> = true`, computed by the kernel, twenty in a file (`C<c>`), and the theorem `holes_z`: over every open part there is a zero with w2 in `Tb` (`A`). What a tube is stands in the folder `pieces-and-tubes-in-nine-cells-of-the-row-below`, whose files `K4H.*` are of the same kind.

**Joins**, `G5<c>.*`, 364 files. `Data` names the parts of a cell, `B<i>j<j>` puts the pieces along the circle, the trees and the leaves of a base together, `Holes`, `HC..` and `Hcl` deal with the open parts, and `Final` has the theorem of the cell, `cone_cell5<c>`: every solution of the kite equations (`KiteSol`) with the hypotheses `HoleHypR5` and with xi in the cell has real `W2` and `W3`.

## How to call it

    bash make.sh FAH1.T5C52.T47b20pppD OUT

writes `OUT/FAH1/T5C52/T47b20pppD.lean`. Without the last part, `FAH1.T5C52.T47b20ppp` or `FAH1.K5H.HT47b20ppp`, all files of that tree are written. A file takes at most some seconds, the whole family took three processor minutes. Needed: Python 3.8 or later without any package. `PYTHON` names another Python.

## Data

* `data/trees.xz`: one line for each tree: cell, base, number of the signs, end of the name of the file of the search, the square, and the tree, one letter for each node. The trees and the squares were found by a search that is not in this folder.
* `data/holes.tsv`: which trees have files for their open parts.
* `data/joins.xz`: the 364 joins, kept as they are.

The boxes follow from the path in the tree. The numbers of a tube over an open part are computed from its box, the signs and the middle of the square.

## Does it repeat to the byte

Yes. Every one of the 8,216 files was written by this program and has the listed SHA-256. All of them were written with Python 3.13.5 on an AMD processor and once more on an Intel processor (Debian 13), the files in `samples/` with Python 3.14.4 and a newer C library, always with the same bytes. Processors of another kind than x86-64 were not tried.

Only the numbers of the open parts come out of double arithmetic. Nothing in them hangs on the processor's vector units, on a matrix library or on the C library: the square root of a complex number is written out, in `program/records.py` after Python's own source and, for the length |x + y i| that it uses, in `program/length_after_glibc.py` after a file of the GNU C Library (LGPL-2.1-or-later), which says what was taken from there and what was changed.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules.
