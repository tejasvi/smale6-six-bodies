# Lattices of discs along one complex coordinate, near boxes in two masses

    bash make.sh C143NRE1K.E1KB.G191040A901.L OUT      writes OUT/C143NRE1K/E1KB/G191040A901/L.lean
    bash make.sh --lattice G191040A901 OUT             all files of one lattice
    bash make.sh --all OUT 64                          all files, 64 processes

24,284 Lean files, 901 lattices, 1.6 GB of text. The program computes the 82,127 cells of the lattices again from one table of 0.4 MB, `data/lattices.tsv`. It needs a C compiler and Python, no package, and gives the same bytes on every processor.

## What a lattice says

A box is a rectangle in the second and the third mass, m2 and m3. Over it the solutions of a system of six polynomial equations in six complex unknowns p2, p3, w2, q12, q13, q23 are followed. Near some boxes the masses are a bad guide: two solutions meet, or a coordinate grows without bound. There the files take one complex coordinate e of the solution itself as parameter, and m3 becomes an unknown:

| chart | parameter e | the other five coordinates | lattices | files |
|---|---|---|---|---|
| 3 | P2 = 1 / p2 | rho, w2, q12, q13, Q23 = q23 / p2 | 591 | 15,615 |
| 31 | rho = p2 / p3 | P2, w2, q12, q13, Q23 | 201 | 5,508 |
| 2 | p2 | p3, w2, Q12 = q12 / p2, q13, q23 | 109 | 3,161 |

The plane of e is covered by discs of radius h, from 1/64 to 1/2048, around the points (i + j sqrt(-1)) h, small enough for the tests to pass. A cell is one disc together with the range of m2. For each unknown it holds a polynomial of degree 6 to 8 in m2 and e, further an approximate inverse of the matrix of derivatives with cubic polynomials as entries, and two radii. The test (Krawczyk's) shows: for all m2 and e of the cell the system has exactly one solution within the larger radius of the polynomials, and it lies within the smaller one. In each of the eight directions there is either a neighbour whose larger radius holds this solution on the overlap, or m3 cannot be a mass of the box there, because it is not real or lies outside. So the lattice is closed: a solution over the box cannot leave it.

| file | content | files |
|---|---|---|
| `L` | the cells, each packed into one whole number; the table of neighbours; the box | 901 |
| `P<k>` | `ok<i>`: cell i passes the test; `lat<i>`: it fits its neighbours. One to six cells a file | 19,567 |
| `S` | chart 2 only: range of m2 and radius of each cell | 109 |
| `A2` | all cells together | 901 |
| `K` | in the core of each cell (three quarters of the radius) every nondegenerate solution at real masses has one of the reasons of `KillPred`: the derivative of m3 along the cell is not 0 there, so that the solution is a simple one and the determinant is not 0, or the solution itself is real; in four cells of G192044T120h the square of the fifth mass is not a positive real number instead (below) | 901 |
| `W` | `fourW : Four (boxSet m2c h2 m3c h3) T`, see below, and the same with a bound for the solutions (`escSetFacts`) | 901 |
| `PD` | the cells unpacked, compared with `L` (`keys`) | 901 |
| `SA` | at one point (m2, m3) of the box: the solutions in some named boxes lie in T | 103 |

`T` is the set of all (m2, m3, z) with a solution z carried by a cell. `Four` says: T is closed; over each pair of masses it holds finitely many nondegenerate solutions; with such a solution over the box all points near it over the box belong to T; and for each such solution one of the reasons of `KillPred` holds: p2 and p3 are real, or the square of the fifth mass is not a positive real number, or a certain determinant is not zero.

## The table

A line of `data/lattices.tsv`: name, chart, form (below), 1/h, longest step of the continuation (0 = 0.004), tolerance of Newton's method, number of cells, cells in a file `P`, whether the tests are called through the faster copies of the library `C143NRCOV.Twin` (1), masses of the start value (`-` = middle of the box), the start value (P2, rho, w2, q12, q13, Q23) as real:imaginary, the box (middle and half width in m2, the same in m3, in units of 2^-60), for `SA` the point and the boxes, and in one case the name that the comment of `W` carries.

`program/lattice.py` starts at the cell of the start value and adds neighbours as long as m3 can be in the box. `program/cells.py` computes one cell: Taylor coefficients from 16 x 16 points around its middle, then the bounds in whole numbers, step by step as the Lean functions do it, and the first radius that leaves a factor two. `program/exclude.py` finds the reasons in `K`, `program/texts.py` writes the files.

The last digits of the coefficients depend on the start value down to its last digit and on the order of all operations. `program/numbers.c` does each of them in one fixed order. The lattices were first computed on two kinds of processors, where a common library solves linear systems in different orders: form 0 is the order with AVX-512, form 1 the one without.

## Two texts

`K` and `W` of G192044T120h stand in `data/texts`: in four of its 220 cells none of the ways in `exclude.py` passes. For these four, `K` shows that the square of the fifth mass is not a positive real number in the whole cell (`m5OK`), which is another reason of `KillPred`, and `W` puts both kinds of cells together by a lemma of its own (`C143FoldLatM5V1`).

## Where the numbers come from

The start values are solutions over the middle of a box or over a point of its edge, followed there from solutions already known. None of this enters the proof: Lean tests the numbers of every cell in whole-number arithmetic, whoever made them.

## Versions and time

gcc 15.2.0, Python 3.13 and 3.14. Lean 4.35.0, Mathlib at commit 56a005855ea1. A file needs its lattice as a whole: a second to some two minutes; `--lattice` writes all files of a lattice in the same time. All files: about three processor hours. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 24,284 files was written by the program of this folder, once on AMD processors and once more on an Intel processor, with the same sums. 23,492 have the SHA-256 of the list of Lean sources, the other 792 differ from it by the comment named below and by nothing else.

## What does not repeat to the byte

The comment at the head of `W` names the file of the lattice; in charts 3 and 31 it says `lat3.json` here in place of a longer name. These 792 files have another SHA-256 than in the list of Lean sources; `data/new_sums.tsv` gives for each the sum of the published text and the sum of the text as written here. With the old comment each of them has the sum of the list. No line outside the comment differs.
