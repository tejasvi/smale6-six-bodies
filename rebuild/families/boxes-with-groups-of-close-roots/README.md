# Boxes in two parameters, with groups of close roots

This folder writes 161,402 Lean files: all modules whose names begin with `T1C_C1XT`, `T2C_C1XT` or `T3C_C1XT`. They belong to input 6; each tile is used by the module `TR1I6.C.<tile>` of the same name.

## What the files say

A *tile* is a box of the chart `XT`: two real parameters `x` and `t = 1/y`, centre `(c1, c2)`, half widths `r1`, `r2`. The last file of a tile, `.._Final`, proves

    theorem tile_<tile>_covered : BoxCovered1 C1Chart.XT c1 c2 r1 r2

that is: at every point of the first kind (a kind of points that are not real) whose two parameters lie in the box, a certain system of linear equations has only the zero solution (`J7Inj`). The box is cut into halves until every part has a certificate. A certificate encloses all 120 solutions `(s, v)` of a polynomial system over the whole part, each in a Taylor model of order 6 with a remainder, and shows for each solution that it cannot be a true point. Where some of the 120 roots come so close together that they cannot be told apart, they are enclosed as one *group*: a polynomial of low degree, some test points, and small squares of the plane that are shut one by one. All numbers are whole numbers with 128 binary digits behind the point. Lean's kernel computes everything again; a wrong number would be refused.

| modules (`<tile>` = `C1XTm_xM13_tM25_h5` and so on) | number | content |
|---|---|---|
| `T?C_<tile>_L<i>_D` | 10,738 | the numbers of part `i` |
| `T?C_<tile>_L<i>_S`, `.._P<k>` | 118,118 | the kernel's test of the part: its frame (`S`) and twelve of its roots (`P`) |
| `T?C_<tile>_L<i>_L`, `.._N<k>`, `.._T<k>` | 32,376 | only for the 4,265 parts with a group: place of the group, one test point, one disc cut into squares |
| `T?C_<tile>_Anc`, `.._Final` | 170 | the constants of a tile; the theorem of the tile, put together from its parts |

`T1C`, `T2C`, `T3C` are three editions of the same writer (1, 5 and 79 tiles). In three tiles the name goes on with `_q..`: these are quarters, and quarters of quarters, of the tile.

## How to call it

    bash make.sh T3C_C1XTm_xM13_tM25_h5_L10_D OUT      one file with numbers: about two minutes on one processor
    bash make.sh T3C_C1XTm_xM13_tM25_h5_L10_P3 OUT     a file without numbers: a few seconds, all such files of the tile at once
    bash make.sh --tile T3C_C1XTm_xM13_tM25_h5 OUT     a whole tile (715 files, 126 MB) on all processors
    bash make.sh --names                               the names of all modules

It needs Python 3.10 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder. The writers are plain Python and use whole numbers and mpmath; ordinary floating numbers only choose starting values. All 161,402 files together are about 25 GB of text and take some 300 hours of one processor.

## Where the data come from

`data/tiles.tsv` has one line for each of the 85 tiles: name, box, and how the box was cut (`program/write_tiles.py` explains the letters at its beginning). Nothing else is stored. The cuts are not even needed: `python3 program/write_tiles.py --search NAME OUT` finds them again and writes the same files; the stored cuts save half of the time and allow to write a single file.

The numbers of a part depend on its box and on the order in which the 120 roots were found on the way from the whole tile down to the part. So the program walks down the same way, and then computes only the part that is asked for.

## Same bytes

All 161,402 files were written with `make.sh` of this folder and compared with the published SHA-256 sums: every one is the same (2026-12-27). 138 of the 10,738 parts with numbers were written a second time, 114 of them with Python 3.14.4 and 24 with 3.13.5, and one whole tile (715 files) once more by the search, without the stored cuts: the same. That the comparison can fail was seen on the way: with the third edition in place of the second for the tiles `T2C` the files `.._T<k>` came out with other sums at once.

Two operations of plain Python, the absolute value and the sum of ordinary complex numbers, give other last digits under other versions of Python or of the C library. They are written out in `program/boxes.py`, so that the bytes stay the same. `make.sh` tells mpmath to use Python's own whole numbers. The absolute value stands in `program/hypot_glibc.py`: it is written after a function of the GNU C Library and stands under that library's licence, LGPL-2.1-or-later.

## Compiling

    lean -j1 --threads=1 -DElab.async=false -o T3C_X.olean T3C_X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A file `P` takes about one minute and up to 7 GB of memory, all others less.
