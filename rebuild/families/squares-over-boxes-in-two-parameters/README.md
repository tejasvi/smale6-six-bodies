# Squares over boxes in two parameters

This folder writes 68,472 Lean files: all modules whose names begin with `XYD_`. They belong to input 6; the tile `XYD_xM<i>_yP<j>_h5` is used by the module `TR1I6.C.C1XY_xM<i>_yP<j>_h5`.

## What the files say

A *tile* is a box of the chart `XY`: two real parameters `x` and `y`, centre `(-i/32, j/32)`, half width 1/32. Its last file proves

    theorem tile_C1XY_xM<i>_yP<j>_h5_covered : BoxCovered1 C1Chart.XY (-i/32) (j/32) (1/32) (1/32)

that is: at every point of the first kind (a kind of points that are not real) whose two parameters lie in the tile, a certain system of linear equations has only the zero solution (`J7Inj`). The tile is cut in four again and again until each box can be covered. The digits 0 to 3 in the names say which quarter was taken (`r`: the whole tile).

Over one box one equation in one complex unknown `s` is left. The disc `|s| <= 1` is covered by squares, once for each of two orientations; next to the rim a second coordinate `w` takes the place of `s`, and round the end `s = 0` a small disc is treated on its own. For each square the kernel computes with Taylor models over box and square, in whole numbers with 64 binary digits behind the point, that no solution there belongs to a true point: two terms of the equation have different sizes, or their phases do not fit, or a quantity that has to be real is not real. Lean's kernel computes everything again; a wrong number would be refused.

| modules (`<box>` = `XYD_xM17_yP19_h5_0` and so on) | number | content |
|---|---|---|
| `<box>_B` | 2,192 | the numbers that all squares of a box share |
| `<box>_P<k>` | 64,004 | trees of squares and the kernel's tests on them, some 200 squares a file |
| `<box>_F` | 2,192 | the theorem of the box, put together from its squares |
| `XYD_xM<i>_yP<j>_h5` | 84 | the theorem of the tile, put together from its boxes |

In ten tiles some boxes are covered by files of another family (`C41C1XYV7_..`) or by a theorem of the library on corners (`TTRRow5.CN.corner_box`). Of the tile `XYD_xM31_yP29_h5` only one box is used, so it has no closing file.

## How to call it

    bash make.sh XYD_xM17_yP19_h5_0_P3 OUT      one file; all files of its box are written with it (half a minute for a small box, up to five hours for the largest ones)
    bash make.sh XYD_xM17_yP19_h5 OUT           the closing file of a tile, at once
    bash make.sh --tile XYD_xM17_yP19_h5 OUT    a whole tile, one process a box, on all processors
    bash make.sh --all OUT                      all files, some 21 GB; about 360 hours of one processor
    bash make.sh --boxes                        the 2,192 boxes with their settings

It needs Python 3.12 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder.

## Where the data come from

`data/tiles.tsv` has one line for each of the 85 tiles: how it was cut into boxes, and for each box a letter for its settings and the number of its files `P`. `data/settings.tsv` says what the letters mean: which of the eight editions of the search was used and with which limits (`program/write_boxes.py` explains the words at its beginning). Nothing else is stored: the search itself is repeated. It is plain Python with whole numbers; ordinary floating numbers only decide whether a square or the box is cut.

Three files of the first days (`data/stored`) were written by an earlier state of the first edition, which differs in one line; they are kept as they are.

## Same bytes

All 68,472 files were written again with this program and the settings of `data/settings.tsv` and compared with the published SHA-256 sums: every one is the same (2026-12-27; Python 3.13.5 and 3.14.4, Intel and AMD server processors).

The numbers in the files are whole numbers, but the search also uses ordinary floating-point numbers to choose approximate inverses and to decide where to cut. Two operations, `abs(z)` and `z ** .5` of a complex number, have other last digits under other versions of Python and of the C library; they are written out in `program/hypot_glibc.py` (after a function of the GNU C Library, under its licence, LGPL-2.1-or-later) and `program/plain.py`, so the version and the processor do not matter. The boxes of one tile were made with a newer version of that library; the word `fused=1` in `data/settings.tsv` marks them.

## Compiling

    lean -j1 --threads=1 -DElab.async=false -o XYD_X.olean XYD_X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A file `P` takes about a minute and up to 3 GB of memory, a closing file `F` up to 8 GB.
