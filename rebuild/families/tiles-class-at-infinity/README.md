# Tiles for the solutions that run through infinity or through zero

A program with its table. It writes 362,244 of the 369,937 Lean files of the package `MMX`, one file or one group of three files per call. The other 7,693 names (`texts.list`) come from another run whose table is not here; they go out as texts.

    bash make.sh MMX_x01m04m04r2g49811n12 OUT

writes `OUT/MMX_x01m04m04r2g49811n12.lean`. For a name that ends in `_P`, `_L` or `_T` the three files of that tile are written together. For many files:

    PROCESSES=16 COMPILED=LIB bash make.sh NAMES OUT

writes all files whose names stand in the file `NAMES` (one a line), sixteen at a time, and keeps the compiled C programs in the folder `LIB`.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

The two free masses run through one box (`m01m04` in the name: the box number in both directions, `m` in front of a number: minus), the third real parameter T runs through a small interval, the first unknown through a small disc that belongs to it; together they are a cell. Over a cell the remaining equations have 120 solutions. Near certain values of the first unknown four of them run through infinity, and the usual chart fails. In a second chart, with the reciprocal of the unknown that becomes large, the four stay bounded. A tile treats these four classes on one cell; the other 116 have their files elsewhere.

* `_P`: the data of the cell as polynomials with radii: the three masses (`PM1` to `PM3`), the square of the first unknown and what the second equation needs of it (`PA`, `PB`), the same for the second chart (`PX1` to `PX5`), and the tube of the first unknown itself (names with `R`).
* `_L`: the four classes `C0` to `C3`. Each has five unknowns as polynomials (`cen`), an approximate inverse (`Y`) and radii (`rad`). `C0_ok` and `C0_tubeT` are one integer test, checked by the kernel; it means that over the whole cell the class has exactly one solution in this tube. `C0_kill` is a second integer test on the tube; it is what excludes the class later on.
* `_T`: the parts together. `TILE_ok`: the data, the tube of the first unknown and the four tubes belong to one cell, the discs around the four classes (`MD`) are right, and the classes are apart. `BLK_ok` says the same as one block; this is the form in which the files of the boxes read it.
* `MMX_<name>n<cell>`: the same three parts for up to twelve cells, joined in one file.

Everything is integer arithmetic, checked by the kernel (`decide +kernel`); the files import a small fixed library.

## What stands where

* `program/make.py`: from the names of the modules to their rows in the table, then the two programs below.
* `program/tile.py`: computes the pins with ordinary floating point numbers and 50-digit numbers, widens them until the integer test of Lean passes (it makes the same test itself), and writes the text.
* `program/rename.py` with `program/names.tsv`: brings imports and two namespaces to the names of the final library.
* `program/lib/`: the equations, the integer arithmetic and the text parts, shared with the other packages on two free masses.
* `program/polynomials.c`, `program/newton.c`: the arithmetic of the polynomials and the Newton steps in C (called by `lib/fast_mul.py` and `lib/newton_same_v1.py`), the same numbers as Python gives, ten times faster.
* `program/same_digits_241.c` with `same_digits.c`: length and square root of complex numbers, written from published formulas, with the last digits that glibc 2.41 gives (see below).
* `data/tiles.tsv.xz`: one row a tile or joined file: name, box and solution, the labels of the four classes, the cells in units of 2^-30, and for every cell four digits: how far the numbers of its four classes were rounded (0 the most, 4 not at all).
* `data/start.npz.xz`: for every box and solution some fifty points along the first unknown with the 120 solutions there, only the labels that are used. These are floating point numbers; nothing depends on their correctness, a wrong one would only make the program fail.
* `data/start_other.tsv`: start points for the cells where the point nearest to the middle of the cell was not the one that was used.

## How it was searched

A covering program walked each passage from the inside to the outside, halved a cell when its test failed and kept the cells that passed. The covering itself is the table; the program here does not search it again. `tile.py --best` is the part that did the search.

## Versions and the last digits

Python 3.13.5, numpy 2.5.5, mpmath 1.3.0, gmpy2 2.3.2 on Debian 13 (glibc 2.41). `make.sh` sets the processor kind for numpy and its linear algebra; with these settings the bytes were the same on AMD processors with and without AVX-512. Newer C libraries (glibc 2.43 was tried) give other last digits for the length and the square root of a complex number. `make.sh` therefore compiles `program/same_digits_241.c`, which computes them as 2.41 does, and lays it in front of the system's library; that needs a C compiler (`cc`). Tried under Ubuntu 26.04 with glibc 2.43 and Python 3.14.4: 27 of 27 texts had our sums. Without a compiler the program runs all the same, but there some certificates get other last digits, and the file has another sum. The program makes the same integer tests as Lean before it writes a file; whether the files above it compile over such a text was not tried.

With a C compiler a cell takes 1 to 2 seconds on one processor, without one 10 to 25; the start takes some 4 seconds.

The last digits hang on the start values, on the C library (see above) and on the order of the floating point operations in the Newton steps. That order is fixed in `program/lib/newton_same_v1.py` and `program/newton.c`; the linear algebra library is not used for them.

Tested: all 362,244 files were written once by this program on Debian 13 and compared: every one has the sum of our list. 56 names were also written in a plain Debian 13 (Python 3.13.5, g++ 14.2) that holds nothing but the needed packages, with the same result.
