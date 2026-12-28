# Tiles along one solution, and their seams

A program for 104,400 Lean files: 36,467 of the package `C143HRA1`, 23,552 of `C143HRLO1H1`, 44,381 of `G7H4TSeam`. As texts they are 14 GB, some 5 GB packed; this folder has 116 MB. (The other files of the three packages are texts in other folders or stand in the library.)

    bash make.sh C143HRA1.A1E5b.U00700 OUT
    bash make_many.sh NAMES OUT

`make.sh` reads nothing outside of this folder. It needs Python 3.9 or later (the standard library) and a C compiler.

## What the files say

Two of the masses are written as m2 = s^8, m3 = s^12 (1 - sigma s^2). Over a region of the (s, sigma) plane single solutions of the equations are followed; the region is cut into rectangles, the **tiles**.

* A file `C143HRA1.<run>.B.....` or `.U.....`, or `C143HRLO1H1.<run>.M.....`, holds 25 tiles, in one of two charts of the six unknowns (`U` the second, all others the first). For each tile: the rectangle, polynomials of degree two in s and sigma for the unknowns, the same for an approximate inverse of the linear part, and six radii, all as whole numbers in units of 2^-60. The kernel evaluates a test on them (`decide +kernel`); from it follows that over the whole rectangle one solution lies in the ball with these radii, and no second one.
* A file `SeamW.<run>.U.....` joins up to 26 neighbouring tiles: at a point of each common edge a solution is certified that lies in the balls of both sides, so both follow the same branch. `SeamW.<run>.P.....G` joins these parts to the whole piece. `PieceXW box leaves` says: there is one continuous branch of solutions over the box that lies in the ball of every leaf over its rectangle.
* Where the rounded edges of two tiles left a gap of some units of 2^-60, one of the two was given a slightly wider box and checked once more: these tiles stand in the files `C143HRLO1H1.<run>.S.....` and, for a second time, `T.....`.
* `G7H4TSeam.<run>.U.....` and `P.....G` (large ones with parts `P.....G.C....`) join the tiles of the first chart in the same way (`PieceXU`); here a leaf may use a part of its tile, or the conjugate solution.
* `BorderW`, `BorderBW`, `AgreeW`, `AgreeBW`, `CovW`: two pieces that meet follow the same solution, and what the pieces cover.

## How the program works

* `data/tiles/<run>.xz`: for each tile the rectangle, the solution at its centre (doubles) and the six radii. `program/tiles.c` leads the solution by Newton steps from the centre to 5 x 5 points of the rectangle, fits the polynomials by least squares, inverts the linear part at the same points, and rounds; `program/tiles.py` writes the text.
* `data/seams/<run>.xz`: the trees by which the tiles are joined, and for each seam which two tiles meet and six radii. The C program starts from the polynomial of the one tile, finds the solution at the middle of the common edge and inverts there; `program/seams.py` writes the text.
* `data/boxes/<run>.xz`: the files `S.....` and `T.....`: which tiles, and the few units by which the box is wider. `data/joins/<run>.xz` and `program/joins.py`: trees, seams and radii for `G7H4TSeam`, as in `data/seams`.
* `data/other_files.xz`: the 6,152 small files of the last kind, as they are (56 MB, 3 MB packed).

The radii were found by the test itself, evaluated in Lean on trial radii; the centres came from a search that followed all eight solutions over a grid of cells. Neither is needed here.

## The last digits

The numbers have more digits than a double, so the last ones hang on the order in which sums and products are formed. The texts were first made with numpy, and its matrix library chooses this order by the processor: with AVX-512 (form 0) or with AVX2 (form 1). `data/runs.tsv` names the form for the tiles and for the seams of each run; in many runs the two differ. `tiles.c` and `fixed_linear.c` do every step in the fixed order of that form. So the texts are the same on every x86-64 processor with fused multiply-add (since about 2013), and neither numpy nor AVX-512 is needed. `make.sh` tries four known tiles each time; on a machine that gives other digits it writes the text all the same, says so and ends with code 3.

One thing stands in a table: with AVX-512 numpy forms the powers of an array in another way, and for 414 of the 4,031 numbers s that occur, s^8 or s^16 differs from the C library by one unit of the last place (`data/powers.tsv`).

All 104,400 files were written by this folder in a bare Debian 13 (gcc 14.2, Python 3.13.5, C library 2.41) and their sums compared with those of the published texts: none is different, none is missing.

A tile takes half a millisecond. All files together take some two processor hours, most of it for writing the text.

The compiled program is kept in the folder for temporary files (`TILES_LIBRARY` names a ready one).

## Compiling

Lean reads only the imported modules. `Elab.async` is switched off in the texts. A tile file needs 1 to 2 GB of memory, a seam file up to 16.

The head comment of a tile file names the program that wrote it first; so the sums are right.
