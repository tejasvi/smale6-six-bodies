# Tiles of the first case of input 6

This folder writes 267,145 Lean files, all modules whose names begin with `C41C1_C1X`, `C41C1XYV6_`, `C41C1XYV7_` or `C41C1Y0V1_`. They are 311 tiles. Every tile ends in one theorem `tile_..._covered`, and the files `TR1I6.C.*` of input 6 join these theorems.

## What the files say

The points of the first case of input 6 have two real parameters `x` and `y`. A chart says which two numbers describe them: `XY` means `(x, y)`, `XT` means `(x, t)` with `t = 1/y`. A tile is a rectangle in this plane. Its theorem `BoxCovered1 chart c1 c2 r1 r2` (centre `c1, c2`, half widths `r1, r2`) says: at every point of the first case whose parameters lie in the rectangle, the homogeneous linear system `J7Inj` has only the trivial solution. The definitions stand in the library, in `R147KTTRW.Case1IfaceNKBV1` and `R147KTTR.CoreV1`.

A tile is halved, in one direction and then the other, until each box is small enough for one certificate. For fixed parameters the equations have 120 complex solutions `s`. The certificate of a box holds, for each of them, a polynomial of degree 6 in the two parameters that follows the solution over the whole box, a radius, and the data that prove by a fixed-point argument that exactly one solution lies within this radius. All 120 are separated from each other, so none is forgotten. For each one the certificate then gives a reason: either no point of the first case belongs to it (a number is not real, has the wrong sign, or an inequality that holds for all such points fails), or the linear system at it can be solved only trivially. Lean's kernel checks all of it with whole numbers of fixed scale 2^128 (`by decide +kernel`).

| file | content |
|---|---|
| `<tile>_Anc` | scale, orders and short names of one tile |
| `<tile>_L<i>_D` | the certificate of box `i`: data only |
| `<tile>_L<i>_S` | theorem `okStruct`: base quantities, exceptional cases, separation of the 120 solutions |
| `<tile>_L<i>_P<j>` | theorem `okP<j>`: up to 24 solutions each (near y = 0: `N<j>`, 27 each, and `F`, the 12 far ones) |
| `<tile>_Final` | puts the boxes together again and states the theorem of the tile |

There are four kits, made one after the other for places where the one before did not close: `C41C1_` (both charts), `C41C1XYV6_`, `C41C1XYV7_` and, near `y = 0` in scaled coordinates, `C41C1Y0V1_`. In the third kit 124 boxes have four solutions through zero, and in 902 boxes two solutions meet and are enclosed together. In 4 tiles 35 boxes are covered by theorems of another family (`TWC_*`, folder of its own).

## How to call it

```
bash make.sh C41C1XYV7_C1XY_xM475_yP417_h9_L0_D OUT    # one file: 10 to 40 seconds for a data file, at once for all others
bash make.sh --tile C41C1Y0V1_C1XY_xM183_yP13_h8 OUT 8 # all files of one tile, with 8 processes
python3 program/case1.py --list                        # only the names
```

It needs Python 3.8 or later and nothing else; the arithmetic with many digits is the package mpmath 1.3.0 (BSD licence, `program/mpmath/LICENSE`), which lies in `program/mpmath` without its own test files and unchanged but for two comments (a mail address and part of a version number taken out). Nothing is read outside this folder. An installed gmpy2 is not used either: `make.sh` sets `MPMATH_NOGMPY=1` (and `MPMATH_NOSAGE=1`), because with gmpy2 mpmath goes over from one way of computing to another at other numbers of digits, and some numbers could get other last digits. `program/double_steps.py` and `program/double_tables.txt` are in part a translation of the GNU C Library 2.41 and are under its licence (LGPL-2.1-or-later, `program/LICENSE_LGPL.txt`); their heads say what was taken and what was changed.

## Where the data come from

`data/tiles.tsv` has one line for each tile: its rectangle, the kit, and the tree of the halvings. `data/starts/` has for each of the 38,057 boxes one line: the 120 solutions `s` at its centre as double precision numbers (near `y = 0` the 108 near ones), and with each a small number that says which square and cube roots to take; packed, that is a little more than 1 KB for a box, 47 MB together. The program improves them by Newton's method to 50 digits, and everything else in the certificate follows by the same steps with whole numbers that the checker in Lean makes. The certificates themselves would be 15 GB packed.

The boxes and the solutions were found by a search: all 120 solutions at the centre of a tile, followed from there to the centres of the halves, and a box is halved when one of its tests fails. The search is not needed here. Its functions are part of the program (`build_c1_tree` and its sisters), so that a reader can see how a tile was cut. Lean checks every box again; a wrong start value would only give a certificate that is refused.

## Same bytes

All files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: 267,145 of 267,145 are the same (59,010 of them under Python 3.13.5 on an Intel machine, the other 208,135 under Python 3.14.4 on an AMD machine).

The small files and 17,066 of the 38,057 data files need only whole numbers and mpmath. In the other 20,991 data files (those of `C41C1_`, 20,398, and of 4 tiles of `C41C1XYV6_`) the first approximation of a solution as a function of the parameters is a fit in double precision. So that it ends in the same last digit everywhere, `program/double_steps.py` makes it from single steps on real numbers: +, -, *, /, square root, and a * b + c rounded once (with whole numbers where Python or the C library does not do it right). Sine, cosine, arctangent and powers are written out there with the steps and tables of the GNU C Library 2.41, and products and quotients of complex numbers are made of real ones, down to the sign of a zero. So the texts do not depend on the processor, the C library or the version of Python.

This was tried with 40 data files of all kits: under Python 3.13.5 and 3.14.4 with a C library whose functions had been made wrong in the last binary digit on purpose, with the variants of the C library for processors without fused multiply-add, and with the way for Python before 3.13 (where a * b + c is rounded once by whole numbers). 160 of 160 came out the same.

With gmpy2 2.3.2 installed (bare Debian 13, Python 3.13.5, AMD processor with AVX-512), 300 files drawn by lot from all four kits, 200 data files and 100 others, came out the same: 300 of 300.

Two details of the search show in the last digits, and the data keep them: in a fit in double precision a real solution carries an imaginary part of plus or minus 1e-62, whose sign decides from which cube root the fit starts; and in 65 boxes a solution lies so close to a singular point that Newton's method had ended with an error of about 1e-53, so the program goes the same way as the search, from the centre of the box that was halved or from that of the box before (last field of `data/tiles.tsv`).

## Compiling

`lean -j1 --threads=1 -DElab.async=false -R . -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`: first `_Anc`, then `_D`, then `_S` and the parts, and `_Final`. The files `_Final` of the kits after the first were compiled with `-j4` in place of `-j1 --threads=1`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A part took one to two minutes on one processor and up to 15 GB of memory; all files together took about 8,300 processor hours.
