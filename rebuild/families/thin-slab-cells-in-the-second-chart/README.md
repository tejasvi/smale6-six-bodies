# Thin slab: the cells in the second chart

This folder writes 133,648 Lean files byte for byte: 25.6 GB of text out of tables of 0.6 MB. They are the parts `C` and `X` of the package `RCRK1S1ZW`, and all of them are used in input 3, by way of the
module `RCRK1S7.ZWC.CoverTop`. The same slab in the first chart, `RCRK1S1R3`, stands as texts in the folder `thin-slab-cover-in-two-charts-as-texts`.

## What the files say

At one end of the curves a chart has a small unknown, sg. The slab is the set of points with |sg| at most 1/32 where the mass ratio r23 = m2/m3 differs from 1 + r13, r13 = m1/m3, by less than
|sg^2 xi3|^2, for r13 from 1/20 to 20 and given signs of three unknowns. The slab is cut into 4,400 pieces: 275 ranges of r13, the four quadrants of sg, two signs of a square root and two
choices of a cube root (`qPj1PMs100`: sign, choice, quadrant, range). Over a piece an unknown, tau, lies in one of three discs (`k0`, `k1`, `k2`). For each of them the quadrant of sg is cut into squares
(`L<level>_<centre>`), and some of these, for a part of the range of r13 (`n<parts>_<number>`), are the cells of this folder.

* For 20,063 cells the bounds hold that the cover of the slab asks for (`CellOKZ`): a formula of some 1,600 operations is evaluated over the whole cell, and its ranges are compared with the bounds.
* In 23,721 squares no point of the slab lies: the range of one product misses the positive real axis, where it would have to lie. They fill the 5,524 larger squares that the cover names, up to parts where |sg| is above 1/32.

| file | number | content |
|---|---|---|
| `C.<cell>_S1` | 20,063 | the box of the cell (`bcs`, `bhs`: 16 centres and half widths), the 15 results of the first 432 steps as Taylor models (`lits`), and the rectangles of the 44 numbers that are divided by (`ents`). The kernel goes through all steps again and compares (`cert`) |
| `C.<cell>_S2` | 20,063 | for each of the 4 or 8 choices of the signs the rectangles of the second stage, some 1,206 steps from those 15 results on (`cert<signs>`), and both stages joined (`staged<signs>`) |
| `C.<cell>_Z` | 20,063 | the comparison of 101 of these rectangles with the bounds (`rectsOK`), a proof that the box holds the coordinates of every point of the slab over the cell (`inBox`), and the result `CellOKZ` (`leaf<signs>`) |
| `X.<square>_S1`, `_S2X`, `_XL` | 23,721 each | the first stage over an excluded square; a second stage of 52 steps for the one product; and that no point of the slab lies in the square (`quarter`) |
| `X.<piece>.k<disc>` | 2,296 | the larger excluded squares over one disc of tau (`excl_..`): each is cut into its quarters, again if need be, until every quarter has such a text or lies outside of the disc with radius 1/32 |

## How to call it

```
bash make.sh RCRK1S1ZW.C.qMj0MMs000.k0L0_m1o64_m1o64_n1_0_S1 OUT       # one file: OUT/RCRK1S1ZW/C/qMj0MMs000/k0L0_m1o64_m1o64_n1_0_S1.lean
bash make.sh --part RCRK1S1ZW.C.qMj0MMs000.k0L0_m1o64_m1o64_n1_0 OUT   # all three parts of a cell; for an excluded square in the same way
bash make.sh --list                                                    # all names
```

Plain Python 3 is enough, no numpy and no other package; nothing outside this folder is read. A cell takes one to three seconds, an excluded square a third of a second.

## The tables

* `data/steps.json.xz`: the formula as a list of steps (sum, difference, product, inverse, power, square root, cube root, constant), for both stages; which results go over into the second stage, which are divided by, and
  which are stated.
* `data/pieces.tsv.xz`: for each of the 4,400 pieces the range of r13, two constants, one cube root of tau with a radius, and four rectangles from the first chart that hold on the whole piece.
* `data/cells.tsv.xz`, `data/quarters.tsv.xz`, `data/squares.tsv.xz`: the cells, the excluded squares with a text of their own, and the larger excluded squares: piece, disc, level, centre, part of the range, and how many
  noise symbols are kept between the two stages (5, 7 or 16).

The cover by cells and the numbers of the pieces were found by a search in floating point. It is not needed here and is not part of this folder: Lean checks every cell, and that the cells fill the slab.

## The same bytes on every machine

`program/taylor.py` goes through the steps as Lean's kernel does: second-order Taylor models in up to 16 noise symbols, all in whole numbers over 2^64 and rounded in a fixed way. In the texts every coefficient stands with 2^512
added, so that it is a natural number. Nothing is computed in floating point but the bounds for the cube roots of the ends of a range of r13; for these the nearest double is taken from a
calculation with 60 decimal digits.

We made all 133,648 files with this folder and compared their SHA-256 with the published list: all are the same. That took some 11 hours of one processor. Samples of every kind were made with Python 3.9 to 3.14, and on Debian 13 with
nothing but its own Python: the same again.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false` and the files that a text imports on `LEAN_PATH`. Seconds on one processor, and memory, as measured on some files of each kind: `S1` 35 to 90 s and up to 13 GB, `S2` 95 to 280 s and up to
12 GB, `Z` and `XL` 17 s and 8 GB. While Lean compiles such a file it reads only the files that it imports and starts no other program.

## What does not repeat to the byte

Nothing known. The head comments name the programs that wrote the files first, and their makers; they are stored in the compiled files and stay as they are.
