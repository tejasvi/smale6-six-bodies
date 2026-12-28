# Boxes in two parameters, with groups of close roots, in two charts

This folder writes 764,523 Lean files: all modules whose names begin with `TWC_`. They belong to input 6; most tiles are used by the module `TR1I6.C.<tile>` of the same name, 35 small boxes by files `C41C1Y0V..`.

It is the continuation of the folder `boxes-with-groups-of-close-roots` (`T1C`, `T2C`, `T3C`): the same way of proof, later editions of the same writer.

## What the files say

A *tile* is a box in two real parameters, centre `(c1, c2)`, half widths `r1`, `r2`; the chart `XT` has the parameters `x` and `t = 1/y`, the chart `XY` has `x` and `y`. The last file of a tile, `.._Final`, proves

    theorem tile_<tile>_covered : BoxCovered1 C1Chart.XT c1 c2 r1 r2          (or C1Chart.XY)

that is: at every point of the first kind (a kind of points that are not real) whose two parameters lie in the box, a certain system of linear equations has only the zero solution (`J7Inj`). The box is cut into halves until every part has a certificate. A certificate encloses all 120 solutions `(s, v)` of a polynomial system over the whole part, each in a Taylor model of order 6 with a remainder, and shows for each solution that it cannot be a true point. Where some of the 120 roots come so close together that they cannot be told apart, they are enclosed as one *group*: a polynomial of low degree, some test points, and small squares of the plane that are shut one by one. For 54 tiles this is done in the *exchanged chart*, in which two of the bodies change places and the box is the image `(1/t, 1/x)` or `(y, 1/x)`; the last lines of `.._Final` carry the result back. All numbers are whole numbers with 128 binary digits behind the point (160 in five tiles). Lean's kernel computes everything again; a wrong number would be refused.

| modules (`<tile>` = `C1XTm_xM13_tM23_h5` and so on) | number | content |
|---|---|---|
| `TWC_<tile>_L<i>_D` | 29,674 | the numbers of part `i` |
| `TWC_<tile>_L<i>_S`, `.._P<k>` | 652,179 | the kernel's test of the part: its frame (`S`) and five or twelve of its roots (`P`) |
| `TWC_<tile>_L<i>_X<k>` | 10,526 | roots that need a sharper test |
| `TWC_<tile>_L<i>_L`, `.._N<k>`, `.._T<k>` | 71,770 | only for the 9,792 parts with a group: place of the group, one test point, one disc cut into squares |
| `TWC_<tile>_Anc`, `.._Final` | 374 | the constants of a tile; the theorem of the tile, put together from its parts |

## How to call it

    bash make.sh TWC_C1XTm_xM13_tM23_h5_L10_D OUT      one file with numbers (D, T): one to five minutes on one processor
    bash make.sh TWC_C1XTm_xM13_tM23_h5_L10_P3 OUT     a file without numbers (Anc, Final, S, P, X, L, N): a second, all such files of the tile at once
    bash make.sh --tile TWC_C1XTm_xM13_tM23_h5 OUT     a whole tile on all processors
    bash make.sh --names                               the names of all modules

It needs Python 3.10 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder. The writers are plain Python and use whole numbers and mpmath; ordinary floating numbers only choose starting values and the centres of the enclosures.

## Where the data come from

`data/tiles.tsv` has one line for each of the 187 tiles: name, edition of the writer, options, box, and how the box was cut (`program/write_tiles.py` explains the letters at its beginning). The cuts were read out of the files `.._Final`. Beside this table only the 36 files with numbers of one small tile, `TWC_C1XY_xM29_yP9_h5_s28b`, are stored as they are (`data/stored`, packed), because no setting of the writers that we have gives these numbers again; everything else is computed.

The numbers of a part depend on its box and on the order in which the 120 roots were found on the way from the whole tile down to the part. So the program walks down the same way, and then computes only the part that is asked for. The search was made in pieces: a tile was first cut to a certain depth (field 4), and the roots were found anew in every piece.

In some tiles the numbers of single roots that ended in 64 binary zeros got a tail afterwards, because long rows of zeros made the kernel slow. The tail is taken out of the SHA-256 of the number itself (function `tails` in `program/write_tiles.py`), so it comes out the same again; the tests hold with the changed numbers.

## Same bytes

All 187 tiles were written whole with `make.sh --tile` by this edition of the folder, and the SHA-256 sum of every one of the 764,523 files was compared with the published list: all are the same. This took about 430 processor hours (Python 3.13).

That the comparison can fail was seen on the way: with a wrong start depth or a wrong edition in `data/tiles.tsv` some parts of a tile came out with other sums, in two tiles a single part. Such a tile proves the same theorem, but its numbers are others.

The absolute value, the sum and the square root of ordinary complex numbers give other last digits under other versions of Python. They are written out in the programs, step by step as Python 3.13 computes them, so that the bytes do not depend on the version. `make.sh` tells mpmath to use Python's own whole numbers. `program/hypot_glibc.py` is written after a function of the GNU C Library and stands under its licence, LGPL-2.1-or-later.

## Compiling

    lean -j1 --threads=1 -DElab.async=false -o TWC_X.olean TWC_X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. The files `P` hold five roots in most tiles and take half a minute and 3 GB of memory; where they hold twelve, a minute and up to 7 GB.
