# Quadratic factors and roots on tiles

This folder writes 1,148 Lean files: all files `DblQS.FE1p.M..`, `DblQS.RE1p.M..`, `DblQS.FE1r.M..`, `DblQS.RE1r.M..` and `DblQS.FE1rx.M..`. They are used in input 3, below the theorem of the module `CoreTopFinalV41`, by the modules `MixTile.C.. .QV1`.

## What the files say

The equation for `u = a2` in one of the three mixed classes (`mix1`) is a quartic,

    (u^2 + rho2) (1 + i t + rho2 (1 - i t) u)^2 + rho3^3 (1 - i t)^2 u^2 = 0,     t = s^3,

with three real numbers `rho2`, `rho3`, `s > 0`. A **tile** is a small box in `(rho2, rho3, s)` together with a rectangle in the complex plane. Its ends are whole numbers `x`, which stand for `(x - 2^100) / 2^64`.

| files | number | content |
|---|---|---|
| `DblQS.FE1p.M..`, `DblQS.RE1p.M..` | 146 and 593 | 18,315 tiles on which two roots of the quartic can come close to each other or meet. Theorem `hq_<tile>` (`CollQ.QCertProp`): at every point of the box with `s > 0` the quartic is the product of a polynomial of degree 2 and another polynomial, and every root of the polynomial of degree 2 lies in the rectangle |
| `DblQS.FE1r.M..`, `DblQS.RE1r.M..`, `DblQS.FE1rx.M..` | 128, 278 and 3 | 29,630 tiles, one root each. Theorem `hex_<tile>` (`DblQS.RootSideV1.HexProp`): at every point of the box with `s > 0` the quartic has a root in the rectangle |

Where one certificate for the whole tile is not enough, the box is halved, along the side that moves the roots most, until the parts pass. Each part (a leaf) has its own theorem; `cover_<tile>` says that the parts cover the box, and the theorem of the tile is put together from them. Three tiles were not finished with six halvings: `FE1r` has theorems for those of their parts that passed, and the three files `FE1rx` do the whole tiles with up to ten halvings. In all there are 108,787 leaves.

That the tiles together cover what they have to cover is proved in the files that use them, not here.

## How to call it

```
bash make.sh DblQS.RE1p.M12009 OUT      # one file
bash make.sh --list                     # the names of all files
```

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none). Python 3.11 or later with its standard library is enough. A file with a hundred leaves, the usual size, takes about five minutes for pairs of roots and one to two minutes for single roots; the smallest files take a second. With the package `python-flint` the same numbers come out some five times as fast. All files together take about thirteen processor-hours with it.

## Where the numbers come from

A certificate is a proof by Newton's method with error bounds. For a pair of roots the unknowns are the two coefficients of the quadratic factor `y^2 - q1 y - q0`, with `u = m + d y`; the two equations say that the remainder of the division is zero. For a single root the unknown is `y` itself. The program computes, with whole numbers only:

1. from the start values the approximate solution as a polynomial of degree 5 in the three parameters and the approximate inverse as a polynomial of degree 2 (`core.py`, `newton`);
2. the radii, by the same test as in Lean (`cert.py`, `certificate`; `tm.py` has the same operations as the Lean module `MixTMOpsV4`);
3. a rectangle for the roots, which has to lie in the rectangle of the tile.

The tables in `data/` (9 MB, packed with xz) hold, for each file, its tiles (name, box, rectangle) and for each leaf the way of the halvings (`zlyh`: the lower half in `s`, then the upper half in `rho3`) and the numbers that an ordinary computation in double precision had chosen once: the point `m` (for a pair the middle of the two roots at the centre of the box, for a single root the root there), the length `d` (their largest distance from `m` over 27 points of the box), and the start values of the unknowns and of the inverse, the latter with 20 binary digits. They are stored because their last digits depend on the processor and the library that computed them. Numbers are hexadecimal; `p13` behind a number means times 2^13; the ends of boxes and rectangles are given less 2^100.

A wrong table cannot give a wrong theorem: Lean checks every certificate again.

## Same bytes

All 1,148 files were written with this program and compared with the published list of the SHA-256 sums of the Lean texts: all 1,148 are the same. They were made on AMD processors under Python 3.14 with `python-flint`; 40 of them, the ten smallest and thirty by lot, were made once more on an Intel processor under Python 3.13 with nothing but its standard library: the same bytes. Everything that is computed is a whole number, so nothing depends on the processor, on a library or on its version.

The first comment of every file names the program that wrote it first, and its maker, by short names without another meaning. They stand in `text.py` too, in the lines that print this comment. They stay because Lean keeps this comment inside the compiled file.

## Compiling

`lean -j 1 -DElab.async=false`, Lean 4.35.0. A file reads nothing but its imports: `DblQS.QSide2V1`, `DblQS.CoverV1`, `DblQS.RootSideV1` and the arithmetic `MixTMKitLok160V1`, all written by hand and part of the library. One file takes one to two minutes and up to 10 GB of memory.
