# Lattices of discs along one complex coordinate, third part

    bash make.sh K45ESC.Box.KEE000c.L OUT                writes OUT/K45ESC/Box/KEE000c/L.lean
    bash make.sh --lattice C143OEsc.Box.G151048T58 OUT   all files of one lattice
    bash make.sh --all OUT 64                            all files, 64 processes

50,335 Lean files, 885 lattices, 3.3 GB of text. The program computes the 221,836 cells of the lattices again from one table of 0.3 MB, `data/lattices.tsv`. It needs a C compiler and Python, no package, and gives the same bytes on every processor. The folders `lattices-along-one-complex-coordinate` and `lattices-along-one-complex-coordinate-second-part` hold 3,095 more lattices of this kind; the numerical part (`program/numbers.c`) is the same file in all three.

## What a lattice says

A box is a rectangle in the second and the third mass, m2 and m3. Over it the solutions of a system of six polynomial equations in six complex unknowns p2, p3, w2, q12, q13, q23 are followed. Near some boxes the masses are a bad guide: two solutions meet, or a coordinate grows without bound. There the files take one complex coordinate e of the solution itself as parameter, and m3 becomes an unknown:

| files | charts | lattices | cells | radius h |
|---|---|---|---|---|
| `K45ESC.Box.K*` | 3 | 439 | 189,242 | 1/64 to 1/2048 |
| `C143OEsc`, `C143OEsc2`, `C143OEscB2`, `C143OEscR`, `C143OEscV`, `C143OEscX`, `C143OEscY` | 3 | 264 | 18,542 | 1/32 to 1/1024 |
| `C143NRCOV.Tube` | 3, 31, 2 | 167 | 11,980 | 1/64 to 1/256 |
| `C143NRC10DK.T`, `C143NF1.E1KB`, `C143ZmdE.E1KB`, `C143NF2.Tube` | 3, 2 | 15 | 2,072 | 1/64, 1/128 |

In chart 3 the parameter is P2 = 1 / p2 and the other coordinates are rho = p2 / p3, w2, q12, q13, Q23 = q23 / p2; in chart 31 it is rho, with P2 among the others; in chart 2 it is p2, with p3, w2, Q12 = q12 / p2, q13, q23.

The plane of e is covered by discs of radius h around the points (i + j sqrt(-1)) h, with h from 1/32 to 1/2048. A cell is one disc together with the range of m2. For each unknown it holds a polynomial of degree 6 to 8 in m2 and e, further an approximate inverse of the matrix of derivatives with cubic polynomials as entries, and two radii. The test (Krawczyk's) shows: for all m2 and e of the cell the system has exactly one solution within the larger radius of the polynomials, and it lies within the smaller one. In each of the eight directions there is either a neighbour whose larger radius holds this solution on the overlap, or m3 cannot be a mass of the box there, because it is not real or lies outside. So the lattice is closed: a solution over the box cannot leave it.

| file | content | files |
|---|---|---|
| `L` | the cells, each packed into one whole number; the table of neighbours; the box | 885 |
| `P<k>` | `ok<i>`: cell i passes the test; `lat<i>`: it fits its neighbours. One to eight cells a file | 46,504 |
| `S` | chart 2 only: middle and radius of each cell | 82 |
| `A2` | all cells together | 880 |
| `K` | in the core of each cell (three quarters of the radius) every nondegenerate solution at real masses has one of the reasons of `KillPred`: the derivative of m3 along the cell is not 0 there, so that the solution is a simple one and the determinant is not 0, or the solution itself is real | 862 |
| `W`, in `K45ESC` `F` | `fourW : Four (boxSet m2c h2 m3c h3) T`, see below; `W` also with a bound for the solutions (`escSetFacts`) | 182 and 417 |
| `PD`, `C143OEsc*.PD.<name>` | the cells unpacked, compared with `L` (`keys`) | 446 |
| `SA` | at one point (m2, m3) of the box: the solutions in some named boxes lie in T | 77 |

`T` is the set of all (m2, m3, z) with a solution z carried by a cell. `Four` says: T is closed; over each pair of masses it holds finitely many nondegenerate solutions; with such a solution over the box all points near it over the box belong to T; and for each such solution one of the reasons of `KillPred` holds: p2 and p3 are real, or the square of the fifth mass is not a positive real number, or a certain determinant is not zero.

Names with G are boxes of the grid with middles m2 = 0.052 + 0.004 * 78, m3 = 0.052 + 0.004 * 6 (for G078006) and half width 0.002. The boxes KE000 to KE233, KP000 to KP124 and KW000 to KW003 follow two curves in the plane of the masses along which a solution goes to infinity, up to small m2; there P2 = 0 lies in the lattice and nothing special happens. An X or Y behind the number is a second lattice over the same box, along a pair of solutions beside the first.

Nine lattices (KE205 with `lo` or `hi` at the end) are parts of five larger ones over a smaller range of m3: the same cells, a new table of neighbours; their files `P` use the proofs of the larger lattice, of which only the files needed there are given.

## The table

A line of `data/lattices.tsv`; the first line names the columns:

| column | meaning |
|---|---|
| chart, 1/h, cells, box | as above; the box as middle and half width in m2, the same in m3, in units of 2^-60 |
| form | order of the operations, see below |
| cap, tolerance | longest step of the continuation (0 = 0.004), tolerance of Newton's method |
| a file | cells in a file `P`; behind a colon the numbers of the files given, if not all |
| words | n = `noncomputable def`, d = with a higher limit of recursion in `L`, t = the tests are called through the faster copies of the library `C143NRCOV.Twin`, a = with `A2` |
| its masses, start value | masses of the start value, the start value (P2, rho, w2, q12, q13, Q23) as real:imaginary |
| as it is | 1 = a start value below the real line is taken as it stands, 0 = its complex conjugate |
| more cells | further cells (i, j) where the walk begins |
| floor | no scale of a coordinate is taken smaller (0 here) |
| part of | the larger lattice and the numbers of its cells |
| K | type of the certificates in `K` (2, 4 or 5), for type 2 with the version of their program; m = with a higher limit of recursion; - = no such file here |
| end | the last file: `W`, `F` or none |
| unpacked | PD or the package of the file with the unpacked cells; cells a list (0 = one list), k = `keys` in parts, n = `noncomputable def` |
| point, boxes | for `SA` |

`program/lattice.py` starts at the cell of the start value and adds neighbours as long as m3 can be in the box. `program/cells.py` computes one cell: Taylor coefficients from 16 x 16 points around its middle, then the bounds in whole numbers, step by step as the Lean functions do it, and the first radius that leaves a factor two. `program/exclude.py` finds the reasons in `K`, `program/texts.py` writes the files.

The last digits of the coefficients depend on the start value down to its last digit and on the order of all operations. `program/numbers.c` does each of them in one fixed order. The lattices were first computed on two kinds of processors, where a common library solves linear systems in different orders: form 0 is the order with AVX-512, form 1 the one without.

## What stands elsewhere

The lattices `K45ESC.Box.A*` use a chart of their own and stand in `lattices-along-one-complex-coordinate-corner-chart`. All other files of `K45ESC` (the faces between two boxes, the ways out of a lattice, and `K` and `F` of three lattices, whose certificates are of another kind) are written by `tubes-near-infinity-from-start-points`. The other packages hold more files, which are given as texts: the ways out of and into a lattice (`EF`, `S`, `SI`, `SO`, `OUT`, ...), and `K` of C143OEsc2.Box.G127042T100x, whose certificate is of another kind.

## Where the numbers come from

The start values are solutions over the middle of a box or over a point of its edge, followed there from solutions already known. None of this enters the proof: Lean tests the numbers of every cell in whole-number arithmetic, whoever made them.

## Versions and time

gcc 15.2.0, Python 3.13. Lean 4.35.0, Mathlib at commit 56a005855ea1. A file needs its lattice as a whole: a second to a minute, for the largest ones (2,000 cells and more) up to ten minutes; `--lattice` writes all files of a lattice in the same time. All files: about nine processor hours. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 50,335 files was written by the program of this folder on AMD processors. 50,235 have the SHA-256 of the list of Lean sources, the other 100 differ from it by the comment named below and by nothing else.

## What does not repeat to the byte

The comment at the head of `W` in charts 3 and 31 names the file of the lattice; here it says `lat3.json` and gives the number of cells. These 100 files have another SHA-256 than in the list of Lean sources; `data/new_sums.tsv` gives for each the sum of the published text and the sum of the text as written here. With the old comment each of them has the sum of the list. No line outside the comment differs.
