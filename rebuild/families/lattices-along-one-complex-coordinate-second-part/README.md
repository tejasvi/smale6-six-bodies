# Lattices of discs along one complex coordinate, second part

    bash make.sh E1ESC.Box.G227045.L OUT               writes OUT/E1ESC/Box/G227045/L.lean
    bash make.sh --lattice E1ESC.Box.G227045 OUT       all files of one lattice
    bash make.sh --all OUT 64                          all files, 64 processes

44,316 Lean files, 2,194 lattices, 1.2 GB of text. The program computes the 74,740 cells of the lattices again from one table of 0.7 MB, `data/lattices.tsv`. It needs a C compiler and Python, no package, and gives the same bytes on every processor. The folder `lattices-along-one-complex-coordinate` holds 901 lattices of the same kind that were made later; the numerical part of the two programs is the same.

## What a lattice says

A box is a rectangle in the second and the third mass, m2 and m3. Over it the solutions of a system of six polynomial equations in six complex unknowns p2, p3, w2, q12, q13, q23 are followed. Near some boxes the masses are a bad guide: two solutions meet, or a coordinate grows without bound. There the files take one complex coordinate e of the solution itself as parameter, and m3 becomes an unknown:

| package | chart | parameter e | the other five coordinates | lattices | cells | radius h |
|---|---|---|---|---|---|---|
| `E1ESC` | 3 | P2 = 1 / p2 | rho, w2, q12, q13, Q23 = q23 / p2 | 1,058 | 34,493 | 1/16, 1/32 |
| `E1ESC` | 31 | rho = p2 / p3 | P2, w2, q12, q13, Q23 | 962 | 20,289 | 1/256 to 1/2048 |
| `E1ESCR` | 3 | P2 | as above | 42 | 1,670 | 1/32 to 1/128 |
| `E1K` | 3 | P2 | as above | 127 | 18,078 | 1/128 to 1/512 |
| `E1K` | 31 | rho | as above | 5 | 210 | 1/128 |

The plane of e is covered by discs of radius h around the points (i + j sqrt(-1)) h. A cell is one disc together with the range of m2. For each unknown it holds a polynomial of degree 6 to 8 in m2 and e, further an approximate inverse of the matrix of derivatives with cubic polynomials as entries, and two radii. The test (Krawczyk's) shows: for all m2 and e of the cell the system has exactly one solution within the larger radius of the polynomials, and it lies within the smaller one. In each of the eight directions there is either a neighbour whose larger radius holds this solution on the overlap, or m3 cannot be a mass of the box there, because it is not real or lies outside. So the lattice is closed: a solution over the box cannot leave it.

| file | content | files |
|---|---|---|
| `L` | the cells, each packed into one whole number; the table of neighbours; the box | 2,194 |
| `P<k>` | `ok<i>`: cell i passes the test; `lat<i>`: it fits its neighbours. One, three or four cells a file | 33,591 |
| `S` | in the 241 oldest lattices: middle and radius of each cell | 241 |
| `A2` | all cells together | 2,194 |
| `K` | in the core of each cell (three quarters of the radius) every nondegenerate solution at real masses has one of the reasons of `KillPred`: the derivative of m3 along the cell is not 0 there, so that the solution is a simple one and the determinant is not 0, or the solution itself is real | 2,194 |
| `W` | `fourW : Four (boxSet m2c h2 m3c h3) T`, see below, and the same with a bound for the solutions (`escSetFacts`) | 1,800 |
| `F` | the same for boxes whose other solutions are held by trees of boxes (modules `C143L1b`): T and the solutions of the trees together (`rowTube_four`); with the tests at the corners (modules `C143LC`) the certificate of the box as far as it goes here (`certify`) | 327 |
| `E1K.Box.<name>.PD`, `E1ESC.PDX.<name>`, `E1K.PDX.<name>`, `E1K.PDR.<name>`, `E1ESCR.PD.<name>` | the cells unpacked, compared with `L` (`keys`) | 1,682 |
| `SA` | at one point (m2, m3) of the box: the solutions in some named boxes lie in T | 93 |

`T` is the set of all (m2, m3, z) with a solution z carried by a cell. `Four` says: T is closed; over each pair of masses it holds finitely many nondegenerate solutions; with such a solution over the box all points near it over the box belong to T; and for each such solution one of the reasons of `KillPred` holds: p2 and p3 are real, or the square of the fifth mass is not a positive real number, or a certain determinant is not zero.

A name such as G061001 is a box of the grid with middles m2 = 0.052 + 0.004 * 61, m3 = 0.052 + 0.004 * 1 and half width 0.002; a letter T with a number says from which known solution the lattice started, Q0 to Q3 are quarters of a box in m2. Names with B and D are smaller boxes.

## The table

A line of `data/lattices.tsv`; the first line names the columns:

| column | meaning |
|---|---|
| chart, 1/h, cells, box | as above; the box as middle and half width in m2, the same in m3, in units of 2^-60 |
| form | order of the operations, see below |
| cap, tolerance | longest step of the continuation (0 = 0.004), tolerance of Newton's method |
| a file, older | cells in a file `P`; 1 = oldest style, with `S` |
| its masses, start value | masses of the start value, the start value (P2, rho, w2, q12, q13, Q23) as real:imaginary |
| as it is | 1 = a start value below the real line is taken as it stands, 0 = its complex conjugate |
| more cells | further cells (i, j) where the walk begins. The four quarters of five boxes have them, so that quarters side by side hold the same cells at their common edge |
| floor | no scale of a coordinate is taken smaller. In 852 lattices of chart 31 P2 is nearly zero, and the test needs a larger scale for it |
| K | type of the certificates in `K` (2, 4 or 5), for type 2 with the version of their program; m = with a higher limit of recursion |
| F | - = the lattice has a file `W`; none = neither `W` nor `F`; else version, module of the trees, module of the tests at the corners, 1 = with `certify` |
| unpacked | the modules with the unpacked cells and their style |
| point, boxes | for `SA` |

`program/lattice.py` starts at the cell of the start value and adds neighbours as long as m3 can be in the box. `program/cells.py` computes one cell: Taylor coefficients from 16 x 16 points around its middle, then the bounds in whole numbers, step by step as the Lean functions do it, and the first radius that leaves a factor two. `program/exclude.py` finds the reasons in `K`, `program/texts.py` writes the files.

The last digits of the coefficients depend on the start value down to its last digit and on the order of all operations. `program/numbers.c` does each of them in one fixed order. The lattices were first computed on two kinds of processors, where a common library solves linear systems in different orders: form 0 is the order with AVX-512, form 1 the one without.

## What stands elsewhere

The three packages hold 1,669 more files: the library modules, the ways out of and into a lattice (`OUT...`, `SZ3`, `EF`, `CF`, `S`, `INX`), the faces between quarters of a box (`FC...`, `Face...`), lattices of a single cell (`SUB31`), `F` of seven lattices of `E1ESCR`, and `SA` of G042003T59, whose comment is another one. They are given as texts.

## Where the numbers come from

The start values are solutions over the middle of a box or over a point of its edge, followed there from solutions already known. None of this enters the proof: Lean tests the numbers of every cell in whole-number arithmetic, whoever made them.

## Versions and time

gcc 15.2.0, Python 3.13. Lean 4.35.0, Mathlib at commit 56a005855ea1. A file needs its lattice as a whole: a second to a minute; `--lattice` writes all files of a lattice in the same time. All files: about three processor hours. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 44,316 files was written by the program of this folder on AMD processors. 6,790 of them were written on an Intel processor too, with the same sums; `numbers.c` is the file of the first folder, all of whose texts were written on both. 42,516 have the SHA-256 of the list of Lean sources, the other 1,800 differ from it by the comment named below and by nothing else.

## What does not repeat to the byte

The comment at the head of `W` names the file of the lattice and the run that made it; here it says `lat3.json` and gives the number of cells. These 1,800 files have another SHA-256 than in the list of Lean sources; `data/new_sums.tsv` gives for each the sum of the published text and the sum of the text as written here. With the old comment each of them has the sum of the list. No line outside the comment differs.
