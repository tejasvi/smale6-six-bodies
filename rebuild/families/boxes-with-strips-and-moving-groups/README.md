# Boxes in two parameters, with strips and with moving groups

This folder writes 33,142 Lean files: all modules whose names begin with `T1S_` (11,925) or `PDH2C_` (21,217). They belong to input 6 and are the sisters of the files in the folder `boxes-with-groups-of-close-roots`; each tile is used by the module `TR1I6.C.<tile>`.

## What the files say

A *tile* is a box of the chart `XT`: two real parameters `x` and `t = 1/y`, centre `(c1, c2)`, half widths `r1`, `r2`. The last file of a tile, `.._Final`, proves

    theorem tile_<tile>_covered : BoxCovered1 C1Chart.XT c1 c2 r1 r2

that is: at every point of the first kind (`Case1Pt`, a kind of points that are not real) whose two parameters lie in the box, a certain system of linear equations has only the zero solution (`J7Inj`). The box is cut into halves until every part has a certificate. A certificate encloses all 120 solutions `(s, v)` of a polynomial system over the whole part, each in a Taylor model with a remainder, and shows for each solution that it cannot be a true point. All numbers are whole numbers with 128 binary digits behind the point. Lean's kernel computes everything again; a wrong number would be refused.

On two kinds of places the 120 roots cannot be told apart, and there a part needs more:

- **Strips** (`T1S`). Along a curve in the box (`Delta = A2^2 - mu2 + t^6 mu3 A2^2 = 0`) four of the 120 roots meet in one point `s0`. On a narrow strip along the curve they are written in the coordinate `z = (s - s0) / Delta`, in which they stay apart; the other 116 roots are treated as before, and one more test looks after the curve itself.
- **Moving groups** (`PDH2C`). Some roots come so close together that they are enclosed as one group: a polynomial of low degree, some test points, and small squares of the plane that are shut one by one. The origin of these squares moves with the parameters.

| modules | number | content |
|---|---|---|
| `T1S_<tile>_L<i>_D`, `PDH2C_<tile>_L<i>_D` | 1,601 and 1,633 | the numbers of part `i` |
| `T1S_<tile>_L<i>_S`, `.._P0` to `.._P4` | 9,606 | the kernel's test of the part: its frame (`S`) and its separate roots (`P`) |
| `T1S_<tile>_L<i>_B` | 662 | only for the 662 strips: the four roots near the curve |
| `PDH2C_<tile>_L<i>_S`, `.._P0` to `.._P9` | 17,963 | the same test for the moving groups |
| `PDH2C_<tile>_L<i>_L`, `.._N<k>`, `.._T<k>` | 1,610 | only for the 206 parts with a group: place of the group, one test point, one disc cut into squares |
| `.._Anc`, `.._Final` | 66 | the constants of a tile; the theorem of the tile, put together from its parts |
| `PDH2C_C1XTm_xM27_tM29_h5_Join` | 1 | five tiles and the tile `PDH2W_C1XTm_xM27_tM29_h5_w11111`, which is not in this folder, make up one box |

There are 28 tiles with strips and 5 tiles with groups. In names with `_q..` a tile is a quarter, or a quarter of a quarter, of a larger box; `xa`, `p10`, `p110`, `p1110` and `p11110` are pieces of one box.

## How to call it

    bash make.sh T1S_C1XTm_xM15_tM29_h5_q00002_L0_D OUT      one file with numbers: about a minute on one processor
    bash make.sh PDH2C_C1XTm_xM27_tM29_h5_xa_L200_P3 OUT     a file without numbers: a few seconds, all such files of the tile at once
    bash make.sh --tile T1S_C1XTm_xM15_tM29_h5_q00002 OUT    a whole tile on all processors
    bash make.sh --names                                     the names of all modules

It needs Python 3.10 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder. The writers are plain Python and use whole numbers, mpmath and ordinary double precision. All 33,142 files together are 6.6 GB of text and take about 25 hours of one processor.

## Where the data come from

`data/strips.tsv` and `data/groups.tsv` have one line for each tile: name, box, and how the box was cut (`program/write_strips.py` and `program/write_groups.py` explain the letters at their beginning). Beside them only the short text of `.._Join` is stored.

The numbers of a part depend on its box and on the order in which the 120 roots were found on the way down to it, so the program walks down the same way, and then computes only the part that is asked for. For the moving groups the search was begun once more at 31 boxes that still held open parts; from there on every box found its roots anew. These places are marked with an `r`.

## Same bytes

All 33,142 files were written with this folder and compared with the published list of SHA-256 sums of the Lean texts: 33,142 are the same. The run used Python 3.14.4 and mpmath 1.3.0; a part drawn by lot came out the same under Python 3.13.5 and with another C library.

The length of an ordinary complex number and the sum of several of them give other last digits under other versions of Python or of the C library, and these digits go into the numbers. Both are done in single steps in `program/hypot_glibc.py` and `program/boxes.py`, so that the bytes stay the same. `program/hypot_glibc.py` follows the GNU C Library and stands under its licence, LGPL-2.1-or-later. `make.sh` tells mpmath to use Python's own whole numbers.

## Compiling

    lean -j1 --threads=1 -DElab.async=false -o T1S_X.olean T1S_X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
