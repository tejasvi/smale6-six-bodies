# Squares near a zero weight, second case of input 6

A program that writes 21,972 Lean files byte for byte: 230 small squares in the plane of the second case of input 6, all close to the curve where one weight is zero. The files
`TR1I6.T.*` of input 6 join them with the other squares.

The files have 4.3 GB, nearly all of it digits. They come out of a table of 70 KB (`data/squares.tsv`). A file with numbers takes six to fifteen seconds on one
processor, all 1,940 of them together about six hours; the other 20,032 files take a second in all.

## What the files say

A square is a set of parameters `a2 = u + i v`, `|u - u0| <= h`, `|v - v0| <= h`. The name is its place: `uP53_vP29_h6` is the centre `(53/64, 29/64)` with `h = 1/64`, and each
`_q..` behind it takes one of the four quarters. The last file of a square, `_Final`, holds the theorem `tile_..._j7InjNKB`: for positive masses and a configuration that satisfies the
equations of the case (`TTRMass`, `TTRHypNKB` and the closing equation of `a2` and `a3`) and whose `a2` lies in the square, the linear system `J7` with `dz1 = 0` has only the zero
solution (`J7Inj`).

Near the curve `N1 = 0` the usual coordinates fail, because solutions of the closing equation run together there or go to infinity. So these squares are done in the coordinates
`x = u` and `tau1 = (N1 / N2)^(1/3)`, in which 120 solutions stay apart up to the curve. A square is cut by a tree into regions; over a region the interval of `tau1` is
covered by boxes in `(x, tau1)`.

| file | what it holds |
|---|---|
| `_Anc` | the constants: 128 binary places, polynomials of order 6 |
| `_D<i>` | box `i`: its place, and for each of the 120 solutions a polynomial, a radius and the approximate inverses and roots that the check needs |
| `_P<i>S` | the check that all discs are apart, and the pairs, groups of four and small solutions |
| `_P<i>A<j>`, `_P<i>B<j>` | the check of twelve single solutions: `A` in the unknown `sp`, `B` for those that go to infinity, in `tau1 sp` |
| `_PE` | regions that lie outside, and the interval of `tau1` that belongs to every other region |
| `_Final` | the tree put together, and the theorem |

The check of a solution says two things on the whole box: the disc holds exactly one solution, and this solution is no configuration of the case. Every check is a computation with whole
numbers in Lean's kernel (`by decide +kernel`).

## How the numbers come about

1. `box.py`, `start_solutions`: the 120 solutions at `tau1 = 0` as roots of polynomials, with 50 digits.
2. `roots.py`: each is followed in double precision to the centre of the box, in steps of .005, then to 7 x 7 points of the box; a polynomial of order 6 goes through the values.
3. `box.py`, `certify`: the approximate inverses, square and cube roots, and the first radius that passes the test. The test runs here in the same whole numbers as in Lean.
4. `texts.py`: the texts of all other files out of the tree.

If a digit is wrong, Lean refuses the file; nothing is proved by this program.

Two habits of the first run are in the last digits, and the table keeps both:

* The coefficients get lowest digits from a small number generator, so that the kernel meets numbers of full length everywhere. The boxes of a square were shared among
  several processes, and in each of them the generator ran on from box to box. Every process began with the same number; so it is enough to know how many polynomials a
  process had written before a box (0 to 3,300).
* A process followed the solutions not from `tau1 = 0` each time, but from the nearest place that it had reached before. The table names these places: none for 847 boxes, one for
  618, two to six for the others. Which box went to which process was not recorded; it was found again from the digits of the texts.

`data/squares.tsv` has a line for each square: name; way of adding numbers (`A` or `B`, see `floating.py`); `split` when a pair of solutions under a large disc is written as two single ones;
`old` for nine squares whose pairs are checked by an earlier form of the test; the tree (`x` and `v`: cut in half in this direction, followed by both halves; `o`: outside; `b3-6`: a region over the
boxes 3 to 6); then for each box, with colons between: `e` and `m` (the interval of `tau1` has half width `h = (dx - 1) 2^e` and centre `(2 m + 1) h`, in units of 2^-128), the
numbers of single solutions, pairs, groups of four, small solutions and solutions that go to infinity, the number of polynomials written before, and the places `e.m`.

## Use

    bash make.sh NAME OUT             one file, for example C41T_PM_uP55_vP27_h6_q11_q01_q00_q10_q01_q01_q10_D2
    bash make.sh @LIST OUT LANES      the names in the file LIST, one a line, LANES of them at a time
    bash make.sh all OUT LANES        all files

Every text is held against its SHA-256 (`data/sums.tsv`); one with another sum is named, and the program ends with code 3.

## What it needs

Python 3.9 or newer (`PYTHON=.. bash make.sh ..` for another one than `python3`), nothing else: no package, no compiler, no setting. An installed gmpy2 is not used: `make.sh` sets `MPMATH_NOGMPY=1` (and `MPMATH_NOSAGE=1`), because with gmpy2 mpmath goes over from one way of computing to another at other numbers of digits, and a few files would get other last digits.

The digits do not depend on the machine. All steps in double precision are written out one by one (`steps.py`), so neither the C library nor the version of Python enters. Two versions of
Python were used in the first run, which add complex numbers and take their length in different ways; both ways are written out in `floating.py`.

Not written for this folder: `mpmath` 1.3.0 (BSD licence, `program/mpmath/LICENSE`), `steps.py` and `steps_tables.txt` after the GNU C Library (LGPL 2.1 or later, `program/LICENSE.LGPL-2.1`), and a
few lines of `floating.py` after CPython (`program/LICENSE.PYTHON`).

## How it was tested

All 21,972 files were written with this program from this table and compared with the published list of SHA-256 sums: 21,972 of 21,972 are the same (AMD processors, Python 3.14.4).

All 21,972 files were written once more on a bare Debian 13 with Python 3.13.5 and with gmpy2 2.3.2 installed (AMD processor with AVX-512): 21,972 of 21,972 are the same.

366 files were also made on a bare Debian 13 with Python 3.13.5 and an Intel processor, without a network: one file with numbers of each of 166 kinds, and 200 others by lot; 366 of 366 the
same. 24 files with numbers were made again in each of four ways: with a C library whose functions had been made wrong in the last binary digit on purpose; with the C library's variants for
processors without fused multiply-add and AVX; with the class `Z` in place of Python's own complex numbers; and with whole numbers in place of Python's `math.fma`. 24 of 24 were the same each
time. Two files, one for each way of adding, came out the same under Python 3.9, 3.10, 3.11 and 3.12. When one number of the table is changed, the program names the file and ends with code 3.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof. The files need `-DmaxRecDepth=100000`; `_Final` was compiled with `-j4`, all others with `-j1 --threads=1`, all with
`-DElab.async=false`.
