# Boxes along 1,800 curves of zeros

57,149 Lean files `SmP1.<..>.Box<k>`, all below the theorem of the module `P1G1.FinalV11`. The program writes every one of them again. The names stand in `names/boxes.txt`.

## What a file says

A polynomial system F(x; c) = 0 has as many equations as complex unknowns x (5, 6 or 7); c is a real parameter. Real and imaginary parts together are n = 10, 12 or 14 real coordinates. A file belongs to one interval |c - c0| <= h and holds, as whole numbers in units of 2^-128:

* `P`: for every coordinate a polynomial of degree 10 in c - c0, near a curve of zeros of the system;
* `Y`: an approximate inverse of the slope matrix, degree 5 in c - c0;
* `r` and `K`: for every coordinate a radius and the smaller radius that one Krawczyk step gives;
* `H`: for each of eight parts of the interval a middle and a radius for every coordinate.

The theorems are computations of Lean's kernel. `box_ok`: the test `chkHB` answers yes; the library proves what this means (`RC.HOWinP`): for every c in the interval the system has a zero within `K` of the polynomials, and no other one within `r`. `hull_ok`: on each part of the interval the coordinates of this zero lie in the ranges `H`. `pred_ok` (in the 52,009 files whose system has seven unknowns; only `SmP1.E.E1.P80e1.Box0` has none): on each part m3 and the square of m5 are not both real and at least 0. In 1,129 of these files (system `p1chY_v1`) the last unknown is n = 1/m5; the test takes the square of n there, which is real and positive exactly when that of m5 is. The other 5,139 files belong to charts with five or six unknowns and say nothing about these signs.

The system itself is a list of additions and products in the module that the file imports (`SmP1.Prog.*`).

## How the program works

The boxes of a curve are made one after the other. The next middle c0 is chosen from the width of the last box; the zero is followed there and improved by Newton steps; its power series in c, and that of the inverse slope matrix, are computed and rounded to whole numbers; then the radii `r` are enlarged until the Krawczyk step gives `K` < `r` in every coordinate, computed with whole numbers exactly as the Lean test computes it. If that fails, the interval is made shorter by a fifth. Neighbouring boxes share an end, and there the zero of one lies in the region of the other. The files count from the largest c down.

## Folder

* `program/chain.py`: the curve and its boxes; `program/taylor_test.py`: the test with whole numbers; `program/straight_line.py`: from the formulas of a system to a list of operations; `program/make_file.py`: the Lean text.
* `program/charts/`: the 32 systems: F, its slope matrix J, its derivative Fc in c.
* `data/folders.tsv`: package folder, form of the file, module with the list of operations, curve, number of boxes.
* `data/chains.tsv`: curve, system, start and end of c, first half width relative to c, settings, curve that is continued, number of boxes. `slope_limit=1`: a box with an entry of `Y` above 2^128 is refused; `floor`, `floor_all`: least radius; `round=1`: equal radii for real and imaginary part; `wider=1`: one per cent more where a radius has to be widened.
* `data/zeros.tsv`: the zero at the start of each curve; `data/boxes_before.jsonl`: two boxes that are continued.
* `make_many.sh NAMES OUT [LANES]` runs every curve once and writes all its files.

## Versions and time

Python 3.13 or 3.14 with python-flint 0.9.0 (FLINT 3.6.0); no other library. About ten seconds a box on one processor of a machine that had other work as well; a curve has 1 to 1,650 boxes, and for a box far from the start all boxes before it are made first. All files together took 182 processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## Tried

All 1,800 curves were run with this program and these settings on an AMD processor (Genoa, Debian 13, Python 3.14): 57,149 of 57,149 files have the bytes of the files that were compiled for the proof.

## What does not repeat to the byte

Nothing known with these versions. Another version of FLINT may round the approximate zeros otherwise; the files would then have other last digits and the same statements.

## What Lean reads while it compiles such a file

Nothing but the imported modules, which stand in the library or in the folders of texts. The program itself needs nothing from other folders (`INPUTS.tsv`: none).
