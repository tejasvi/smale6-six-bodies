# Slanted boxes: solutions that are closed by masses and sizes

A branch of solutions of the equations near one of the curves is covered by boxes of the parameters. Most of them stand upright; those of this family are slanted or bent along the curve. Over such a box a solution is stored as a polynomial with whole numbers and a radius. This folder writes, for a set of boxes and a number, two Lean files:

* `R3KS.<set>.K<number>`: for each of its rows the polynomial, the direction of the box, a window for the masses and a tree of smaller boxes, and two theorems: the test `R3SL.chkWB` over the tree gives `true`, and no box of the tree is left open. The proof is one evaluation by the kernel (`by decide +kernel`).
* `R3LS.<set>.F<number>`: what these tests mean for the solutions as the other files use them. `R3SL.TubeKillBdKW` says: take a point of the box, a zero of the equations that lies in the stored tube over it, and the two masses that belong to this zero; if they are positive and lie in the window, then every end that lies over this point, for each of the two lifts, belongs to a set that other files exclude (`Q12F.NoEndK`). The further premises stand in the definition: the third parameter `s` is positive, 0 < |p| < 1 for the point p of the first two, and the zero fulfils the two plain rows of the masses and the equation of an end. `R3SL.TubeKillBdK` says the same without the window. The file imports the first one and the modules `P55L.<set>...` with the solutions.

56,394 files, 28,197 pairs, 1.17 million rows. Every one of them has its SHA-256 in the list of the Lean sources.

## How to run it

    bash make.sh R3KS.LWB546.K0000 OUT

writes the pair to `OUT/R3KS/LWB546/K0000.lean` and `OUT/R3LS/LWB546/F0000.lean`; the name of the second file gives the same pair. Needed are Python 3 (tried with 3.13 and 3.14) and `zstd`. With the package `python-flint` the program is about twice as fast; the texts are the same without it (70 pairs, every 400th of the index, were tried without the package). A pair has 41 rows on average and takes about half a minute (one processor, with python-flint).

## What it reads

* `data/index.tsv`: one line for each pair: set, number, file in `data/records`, place and length of its piece there, form of the second text, number of rows.
* `data/records/part_00.zst` (1.28 GB): the pieces one behind the other, each packed on its own with `zstd`. One line for each row: `[row, module of the solution, its name there, kind, sign, direction, cell, branch, [degrees, centre, half widths, start point, start matrix, radii of the real parts, radii of the imaginary parts]]`, whole numbers only. Rows that this test does not close are not in the table; other families close them.
* `data/windows.tsv`: the window for the masses for each cell and branch.
* `data/plain`: one pair (`R3KS.LWB215.XK0`, `R3LS.LWB215.XF0`) that an older edition of the program wrote with other names; it is copied as it is, each of the two files by its own call.

The start points come from a search in floating point; they are stored whole and not searched again.

Nothing from outside the folder is read, no text of another family and no file of the library (`INPUTS.tsv`: none).

## The same bytes

The program computes with whole numbers only. It is a shortened edition of the program that wrote the files of the list. With the edition of this folder all 56,394 files were written once more by `make.sh` (some 230 processor hours), and each text has the SHA-256 of the list.

## The two forms of the second text

`second` in the index: for a row whose tree has no piece outside the window the file first states the theorem without a window (`TubeKillBdK`) and takes the one with the window from there. `first`: only the theorem with the window (244 pairs).

## Compiling

Lean 4.35.0, options as in `MAP.tsv`. Lean reads nothing but the imported modules.

## Heads

The stored head of a file (`/-! .. -/`) names the program that wrote it and its maker. It is left as it is; the program of this folder writes the same line.
