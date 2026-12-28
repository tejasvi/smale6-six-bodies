# Squares with sixteen sheets beside the seams

This folder writes 381,608 Lean files, the modules whose names begin with `HS2Ch`. They are used in input 35, below the modules `GBC127B1.HpPkg1FinalV2`, `H2bP2FinalV1`, `HX1.J9FinalV1`, `HPAM2FaceAMClosedV1` and `HS1Seam..`.

## What the files say

A seam is one base point, a pair of real numbers `(x2, x3)` that a short name stands for (`S12` is (1/4, 1073/4096)); there are 75 of them. At this point a system of equations in seven complex unknowns has to be solved completely; the closing theorem of a seam says that every solution lies in one of 368 small boxes. The 32 collinear solutions are known explicitly. Each of the others is described by two complex numbers `t` and `r` in one of four charts (`ff`, `ft`, `tf`, `tt`), with |t|^2 and |r|^2 at most 2.

The files of this folder look at the plane of `t` alone. For one base point and one chart the square |Re t|, |Im t| <= 3/2 is cut into 16 x 16 squares, and each of these into quarters, again and again. Call a square **closed** (`CovT`) when for every `t` in it and every `r`, both of absolute value at most sqrt 2, a solution with these `t` and `r` that is not collinear lies in one of the 368 boxes. Every file proves one theorem: **if the squares that this file leaves over are closed, then the square of the file is closed.** The squares left over, around points where two solutions come together, are closed by the cells of the folder `seam-cells`.

For a fixed `t` the first equation F(t, r) = 0 has degree 16 in `r`, so there are sixteen sheets of solutions over a small square. A leaf of the tree names for each sheet a centre z, a slope z' and a radius. Lean checks that for all `t` in the square, with centre `c`, every solution `r` with |r| <= sqrt 2 lies in one of the sixteen discs around z + z'(t - c). Then each disc is closed by one test:

| kind | test |
|---|---|
| 0 | the disc lies outside \|r\| = sqrt 2 |
| 1, 2 | a second equation (two forms of it) has no zero over the square in this disc |
| 4, 5, 6, 7 | the same after the square is cut into 4 or into 16 |
| 3 | some Newton steps show that a solution there lies in one of the 368 boxes |

| file | number | content |
|---|---|---|
| `HS2Ch<point><chart><k>` | 62,400 | square number `k` of a base point and a chart (208 of the numbers 0 to 255; the other squares lie outside \|t\| = sqrt 2) |
| `HS2Ch<point><chart><k>_<path>` | 319,208 | a part of it; each digit of the path, 0 to 3, takes a quarter |

79,802 of these files only join their four parts, 301,806 hold leaves, 5,577,818 in all.

## How to call it

```
bash make.sh HS2ChS12ff024 OUT        # one file
bash make.sh @NAMES OUT               # the files whose names stand in the file NAMES, one a line
bash make.sh --all OUT 64             # all files with 64 processes, 17 GB
python3 program/make.py --list        # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder (`INPUTS.tsv`: none). A leaf takes about 10 ms; one file takes some tenths of a second, all files some 20 hours of one processor.

## Where the numbers come from

Each leaf holds a number of about 900 digits: sixteen times centre, slope, radius and kind, packed. None of these numbers is stored here; `program/leaf_numbers.py` calculates them again:

* The sixteen centres are the solutions of F(c, r) = 0, rounded to 24 binary places, the slopes -F_t / F_r, rounded to 16.
* The radii follow from an exact expansion of F along the line z + z'(t - c): they are 21/20 of the smallest radius that the counting argument allows, rounded up to 16 binary digits.
* The Newton steps of kind 3 are whole-number arithmetic (`program/root_chain.py`).

The search worked with machine numbers, and the packed number holds the sixteen solutions in the order in which its eigenvalue routine had found them. This order hangs on the last digits of a calculation, so it stands in the tables. Three things are kept:

* `data/trees-<point>.tsv.zst`, a line for each of the 832 squares of a base point: the tree (`J` four files, `P` four quarters, `S` sheet leaf, `L` left over, `O` outside |t| = sqrt 2); for each leaf the order, as differences to the order that this program finds (empty: the same); the kinds other than 0 (empty: all are 1); where a centre or slope differs by a last place (`d`); number, precision and steps for a known solution (`r`).
* `data/matrices.tsv.zst`, a line for each base point and chart: the 17 x 17 coefficients of F as the search had calculated them, with their rounding errors (real and imaginary part of the coefficients of t^i r^j, i = 0 to 16, for each i j = 0 to 16).
* `data/points.tsv`: the base points and their constants as whole numbers.

Lean checks every leaf again; nothing about the search has to be believed.

## Every computer writes the same

The program uses whole numbers and single additions, multiplications, divisions and square roots of 64-bit numbers, no library for matrices, sines or powers. Python's complex numbers are used only for terms whose last places do not reach the digits that are kept. Tried on processors of AMD and of Intel (x86-64), with Python 3.14.4 and with Python 3.13.5.

## Same bytes

All 381,608 files were written with this program from this data, and the SHA-256 of every written text was compared with the published list of the Lean texts: every one is the same.

The heads of the files name the programs and the makers that wrote them first, in short names without any other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean --threads=1 -DElab.async=false -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`: a file with leaves imports `HS2<point>Cert3V1`, a joining file its four parts. While Lean compiles such a file it reads only the files that it imports and starts no other program.
