# Lattices of discs along one complex coordinate, corner chart

    bash make.sh K45ESC.Box.AL040.L OUT               writes OUT/K45ESC/Box/AL040/L.lean
    bash make.sh --lattice K45ESC.Box.AL040 OUT       all files of one lattice
    bash make.sh --all OUT 64                         all files, 64 processes

22,839 Lean files, 113 lattices, 0.3 GB of text. The program computes the 22,387 cells of the lattices again from one table of 40 kB, `data/lattices.tsv`. It needs a C compiler and Python, no package. The three folders `lattices-along-one-complex-coordinate...` hold lattices of the same kind in other charts.

## The chart

The boxes lie where both m2 and m3 become small and a system of six polynomial equations in six complex unknowns, taken in its first form, has solutions that run away. The files use two parameters s and t instead, with

    m2 = s^8 t^18,   m3 = s^12 t^33,

and six coordinates y0 .. y5 that stay bounded; `program/system.py` has the six equations. Along a curve in the (s, t) plane two real solutions meet in a fold. There s and t are a bad guide, and the files take y5 as complex parameter e of the solution. One of s and t becomes an unknown:

| chart in the table | slab (in place of m2) | unknown (in place of m3) | lattices | cells |
|---|---|---|---|---|
| 39 | s | t | 106: AE000 to AE019, AH000 to AH011, AL000 to AL073 | 21,358 |
| 40 | t | s | 7: AT000 to AT003, AU000 to AU002 | 1,029 |

## What a lattice says

The plane of e is covered by discs of radius h = 1/64 around the points (i + j sqrt(-1)) h. A cell is one disc together with the range of the slab. For each unknown it holds a polynomial of degree 6 to 8 in the slab parameter and e, further an approximate inverse of the matrix of derivatives with cubic polynomials as entries, and two radii. The test (Krawczyk's) shows: for all points of the cell the system has exactly one solution within the larger radius of the polynomials, and it lies within the smaller one. In each of the eight directions there is either a neighbour whose larger radius holds this solution on the overlap, or the unknown one of s and t cannot lie in the box there, because it is not real or lies outside. So the lattice is closed: a solution over the box cannot leave it.

| file | content | files |
|---|---|---|
| `L` | the cells, each packed into one whole number; the table of neighbours; the box (`m2c`, `h2`: middle and half width of the slab, `m3c`, `h3`: of the unknown) | 113 |
| `Q<k>` | `ok<k>`: cell k passes the test; `lat<k>`: it fits its neighbours | 22,387 |
| `A3` | all cells together | 113 |
| `K` | in the core of each cell (three quarters of the radius) every nondegenerate solution at real masses has one of the reasons of `KillPred`: the derivative of the unknown one of s and t along the cell is not 0 there, so that the solution is a simple one and the determinant is not 0, or the solution itself is real | 113 |
| `F3` | `fourW`: the four facts, see below, over the image of the box in the plane of the masses; `closedB`: this image is closed | 113 |

`Four B T` for the set T of all (m2, m3, z) with a solution z carried by a cell says: T is closed; over each pair of masses it holds finitely many nondegenerate solutions; with such a solution over B all points near it over B belong to T; and for each such solution one of the reasons of `KillPred` holds: p2 and p3 are real, or the square of the fifth mass is not a positive real number, or a certain determinant is not zero.

The box AT000 begins at t = 0. Its files have a few more lines (`xi<k>`, `hxi`, `bottomM`): e is positive on every cell, the point (0, 0) is added to the box.

## The table

A line of `data/lattices.tsv`: lattice, chart (39 or 40, as above), form, 1/h, longest step of the continuation (0 = 0.004), tolerance of Newton's method, number of cells, slab parameter and unknown of the start value, the start value (y5, y0, y1, y2, y3, y4), the box (middle and half width of the slab, the same of the unknown, in units of 2^-60), and the versions of the programs named in the heads of `L`, `K`, `A3` and `F3`.

`program/lattice.py` starts at the cell of the start value and adds neighbours as long as the unknown can be in the box. `program/cells.py` computes one cell: Taylor coefficients from 16 x 16 points around its middle, then the bounds in whole numbers, step by step as the Lean functions do it, and the first radius that leaves a factor two; radii that are far off are skipped by an estimate. `program/exclude.py` finds the reasons in `K`, `program/texts.py` writes the files.

The last digits of the coefficients depend on the start value down to its last digit and on the order of all operations. `program/numbers.c` does each of them in one fixed order, that of a processor with AVX-512 (form 0), on every processor. High powers are the exception: `pow` and, from the hundredth power on, `cpow` of the C library take them, as in the first computation. The texts were compared with the GNU C library 2.41; another C library can give other last digits. Lean accepts such files all the same, but their SHA-256 is another one.

## Where the numbers come from

The start values are solutions near the middle of a box, followed there along the fold from solutions already known. None of this enters the proof: Lean tests the numbers of every cell in whole-number arithmetic, whoever made them.

## Versions and time

gcc 15.2.0, Python 3.13. Lean 4.35.0, Mathlib at commit 56a005855ea1. A file needs its lattice as a whole, one to two minutes; `--lattice` writes all files of a lattice in the same time. All files: about two processor hours. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 22,839 files was written by the program of this folder on AMD processors and has the SHA-256 of the list of Lean sources.
