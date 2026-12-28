# Special squares of the second case, by a second search

A program that writes 6,034 Lean files byte for byte: 125 small squares in the plane of the second case of input 6 where the general certificate does not work and that are not close
to a zero weight (those come out of `squares-near-a-zero-weight`). The files `TR1I6.T.*` of input 6 join them with the other squares.

The files have .9 GB, nearly all of it digits. The program and its tables have 3 MB. A square takes two to twenty minutes on one processor, all 125 together about twelve hours.

## What the files say

A square is a set of parameters `a2 = u + i v`, `|u - u0| <= h`, `|v - v0| <= h`. The name is its place: `uP53_vP29_h6` is the centre `(53/64, 29/64)` with `h = 1/64`, and each
`_q..` behind it takes one of the four quarters. The last file of a square, `_Final`, holds the theorem `tile_..._j7InjNKB`: for positive masses and a configuration that satisfies the
equations of the case (`TTRMass`, `TTRHypNKB` and the closing equation of `a2` and `a3`) and whose `a2` lies in the square, the linear system `J7` with `dz1 = 0` has only the zero
solution (`J7Inj`).

A square is cut by a tree into smaller boxes until every solution of the closing equation is dealt with: a disc that holds exactly one solution on the whole box, and the proof that this
solution is no configuration of the case. A solution that is done on a box needs no more care on the parts of that box. Two kinds:

* 103 squares `PM_..` (3,630 files), computed with 256 binary places. In 51 of them some solutions lie so close together that they are enclosed as one group.
* 22 squares inside `PP_uM31_vM55_h6_q00_q01` (2,404 files), computed with 128 binary places. They surround the point `a2 = -1/2 - (sqrt 3 / 2) i`, a cube root of 1, where 12 of the 108
  solutions run together. The other 96 get discs as usual; the 12 are not followed one by one, a count over the whole box says how many there can be (`BXB.boxCovered_pack`).

| file | what it holds |
|---|---|
| `_Anc` | the constants, and the discs that later boxes refer to |
| `_D<i>` | the numbers of the discs: polynomials, radii, approximate inverses and roots |
| `_CL<i>` | the numbers of a group, or of a count |
| `_P<i>` | the checks, one part each: computations with whole numbers in Lean's kernel (`by decide +kernel`) |
| `_Final` | the tree put together, and the theorem |

If a digit is wrong, Lean refuses the file; nothing is proved by this program.

## What is in the folder

| file | what it does |
|---|---|
| `program/make_texts.py` | finds the program of a square in `data/squares.tsv`, runs it, takes the files that were asked for and compares them |
| `program/base/` | polynomials in the two variables of a box with whole-number coefficients, step by step as Lean computes them; the discs, their tests and the Lean texts |
| `program/first/` | the search over the 103 squares, in three editions (`follow_h.py`, `follow_f.py`, `follow_t.py`; they differ in how four solutions with a small second unknown are followed), and the groups: `folds.py`, `pairs.py`, `cluster.py`, `series.py` |
| `program/second/` | the search over the 22 squares and the count: `box.py`, `make.py`, `leaf.py`, `follow.py` |
| `program/ways.py`, `program/steps.py` | double precision with the same last digit on every machine |
| `program/divide.py` | two steps that nine squares went through afterwards: data marked `noncomputable`, long checks proved in parts |
| `data/squares.tsv` | square and program |
| `data/picks.tsv` | for the 22 squares: the points at which the count looks, found once by a random search |
| `data/sums.tsv` | the SHA-256 of every file |

Some texts carry the short name of the program part that wrote them in a comment at their head. They stand there because the published texts have them.

In three places the programs differ from those of the first run, so that the same digits come out on every machine and at every speed: the steps in double precision are written out; the points of
the count stand in a table and are not searched again; and one root finder is left out that had twelve seconds of time, never came to its end in them, and was then replaced by the one that
is used here (the order of the solutions hangs on it).

## Use

    bash make.sh NAME OUT             one file, for example C41T_PM_uP49_vP33_h6_q11_q11_q01_q10_q01_q10_q10_q10_q01_q01_q01_P00
    bash make.sh @LIST OUT LANES      the names in the file LIST, one a line, LANES squares at a time
    bash make.sh all OUT LANES        all files

A square is always computed as a whole, also for one file. Every text is held against its SHA-256; one with another sum is named, and the program ends with code 3.

## What it needs

Python 3.9 or newer (`PYTHON=.. bash make.sh ..` for another one than `python3`), nothing else: no package, no compiler, no setting. An installed gmpy2 is not used: `make.sh` sets `MPMATH_NOGMPY=1` (and `MPMATH_NOSAGE=1`), because with gmpy2 mpmath goes over from one way of computing to another at other numbers of digits, and a few files would get other last digits.

The digits do not depend on the machine. The checks run in whole numbers, and most numbers of the texts come from `mpmath` with 30 or more digits; but on boxes that are not very small the
middle of a disc passes through double precision. The first run used Python 3.14, which adds complex numbers with a correction and takes a length with a fused multiply-add; `ways.py` writes
these steps out one by one, and `steps.py` the functions of the C library, so that neither the version of Python nor the C library enters.

Not written for this folder: `mpmath` 1.3.0 (BSD licence, `program/mpmath/LICENSE`), `steps.py` and `steps_tables.txt` after the GNU C Library (LGPL 2.1 or later, `program/LICENSE.LGPL-2.1`), and a
few lines of `ways.py` after CPython (`program/LICENSE.PYTHON`).

## How it was tested

All 6,034 files were written with this program from these tables and compared with the published list of SHA-256 sums: 6,034 of 6,034 are the same (AMD processors, Debian 13, Python 3.13.5).

All 6,034 files were written once more on a bare Debian 13 with Python 3.13.5 and with gmpy2 2.3.2 installed (AMD processor with AVX-512): 6,034 of 6,034 are the same.

Some squares were made again in other ways:

| what was different | files | the same |
|---|---|---|
| a C library whose functions had been made wrong in the last binary digit on purpose | 245 | 245 |
| the C library's variants for processors without fused multiply-add and AVX | 275 | 275 |
| Python 3.9.25 | 126 | 126 |
| Python 3.12.13 | 148 | 148 |

When a number of `data/picks.tsv` that the program uses is changed, the program names the files that come out otherwise and ends with code 3.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof. The files need `-DmaxRecDepth=100000`; `_Final` was compiled with `-j4`, all others with `-j1 --threads=1`, all with
`-DElab.async=false`.
