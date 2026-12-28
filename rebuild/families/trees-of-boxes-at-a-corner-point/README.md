# Trees of boxes at a corner point: five solutions over a rectangle of parameters

A program that writes the 8,190 Lean files `C143CORNU.CPData.*` (input 20 of the proof): 6,140 files with the leaves of five trees, 2,045 files that join four others, and
5 last files. The files have 1.3 GB, nearly all of it digits. The program computes the digits anew from five approximate solutions; only the shapes of the trees and the
radii of the leaves are stored (`data/`, 14 MB). It takes a few thousandths of a second for a leaf, half an hour for everything on one processor.

## What the files say

Near the point where all solutions of this kind run together, new coordinates make the six equations regular: parameters `u` in [0, 1] and `t` in [0, 0.3], unknowns `y0` to `y5`,
and `m2 = 1 - u t^5`, `m3 = 1 - t^5` for the masses. At `t = 0` five solutions start (up to symmetry). For each of them (`S0` to `S4`) a tree cuts the rectangle of the parameters
into boxes, 384,881 in all. A box that is not cut further is a leaf, with 150 whole numbers at the scale 2^60:

* a polynomial of degree 2 in the two parameters for each unknown (72 numbers), and six radii;
* an approximate inverse of the matrix of derivatives (72 numbers).

`checkSheetTreeG cpLCy .. = true`: the kernel checks in whole numbers that at every point of the box exactly one solution lies within the radii around the polynomials, that a
determinant (`K_CP`) has no zero there, and that the balls of neighbouring leaves fit into each other along their common edge. So each tree follows one solution over the whole rectangle.

## How the numbers come about

| file | what it does |
|---|---|
| `chart.py` | the equations as a list of 120 steps on power series in `t`, the five approximate solutions, the boxes |
| `corner.c` | Newton's method, the solution followed from the middle of the rectangle to a box and from box to box; for a leaf the solution at nine points of the box, and the inverse in its middle |
| `fit.c`, `fit_constants.h` | the polynomial of degree 2 that fits the nine values best, digit for digit as LAPACK's `zgelsd` gives it (the matrix is always the same, so its factors are constants) |
| `linear.c` | linear equations and inverses, digit for digit as the matrix library of the first run gave them |
| `lean_text.py`, `make_texts.py` | write the Lean text, and compare it with the published sums |

`data/sheet<k>.txt.xz`: the first line is the tree, box by box (`s` cut into four, `l` leaf, `r` cut later than the others: its four parts start from the polynomial of the uncut box);
then a line for every leaf with its six radii, in hexadecimal digits. **The radii are stored, the program does not compute them**: they were chosen by the test itself, and
then enlarged until neighbours fitted together. `data/sums.tsv.xz`: every file, its SHA-256, and the SHA-256 of the text that was compiled.

Nothing is proved by this program. If a digit is wrong, Lean refuses the file.

## Same bytes

neutral head: one line of every file, the comment `/-! .. -/`, named a path; here it has other words, with the same number of lines. Nothing else differs: with the old
words all 8,190 texts have the SHA-256 of the texts that were compiled (all of them were written and compared). `data/sums.tsv.xz` has both sums.

## Use

    bash make.sh NAME OUT             one file, for example C143CORNU.CPData.S2.L30013, at OUT/C143CORNU/CPData/S2/L30013.lean
    bash make.sh @LIST OUT LANES      the names in the file LIST, one a line, LANES of them at a time
    bash make.sh all OUT LANES        all 8,190 files

Every text is held against its SHA-256; one with another sum is named, and the program ends with a fault.

## What it needs

Python 3.8 or newer, without any package, and a C compiler (`PYTHON=.. CC=.. bash make.sh ..` for others than `python3` and `gcc`). The folder reads nothing from outside.

The last digits come from double precision, so the order of the operations counts; the three C files fix it. They must be compiled without fused products of the compiler's own
(`-ffp-contract=off`, no `-ffast-math`), as `make.sh` does; then every processor and compiler that keeps the rules of IEEE arithmetic gives the same digits. No matrix library is used.

## How it was tested

All 8,190 files were written anew by this folder, in the form in which it lies here, in a bare Debian 13 with its own Python 3.13.5 and gcc 14.2, on an AMD processor with
AVX-512, in 26 minutes of processor time: every one has the first SHA-256 of `data/sums.tsv.xz`. Before that the same files were written with the old comment line, with an
engine that gcc 15.2 had compiled for processors with AVX2: every one had the SHA-256 of the text that was compiled. It was not tried on a processor of another maker.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof. The files were compiled with `--threads=1`.
