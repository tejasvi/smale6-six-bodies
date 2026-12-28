# Tiles round a complex centre, where the plain disc would meet a singular point

A program with its table. It writes 80,976 of the 92,247 Lean files of the package `MmzT`: 5,784 of its 6,447 tiles, fourteen files each. The other 663 tiles (11,271 files, their names begin with `MmzT_p` or `MmzT_y`), where twelve solutions come together at a triple curve and are taken as four triples, are not written here; they go out as texts, in the folder `tiles-at-singular-solutions`.

    bash make.sh MmzT_z3m27p14q0z_00 OUT

writes all files of this tile, `OUT/MmzT_z3m27p14q0z_00_base.lean`, `.._x0.lean` to `.._x11.lean` and `OUT/MmzT_z3m27p14q0z_00.lean`; the name of any file of a tile will do. For many files:

    PROCESSES=16 COMPILED=LIB bash make.sh NAMES OUT

writes the tiles of all names in the file `NAMES` (one a line), sixteen at a time, and keeps the compiled C programs in the folder `LIB`.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

The two free masses run through a small box; `m27p14` in a name is the number of the large box in both directions, `m` in front of a number: minus. The first unknown is written as a = 1 + s^2 (`a1`: the square of the first unknown; `b1`, `ab`: that of the second, and their quotient), and s runs through a disc with a complex centre; the third parameter T is free. Over such a tile the remaining equations have 120 solutions, all in closed form at s = 0.

* `<tile>_base`: the constants of the tile (`τz`: masses, half width, centre and radius of the disc of s, units of 2^-30) and for every class a record of discs that contain it;
* `<tile>_x0`, `<tile>_x1`, ..: ten classes each: five unknowns as polynomials of degree 6 in the two masses and s, radii, an approximate inverse of the linear part, lower bounds. One integer test for each class says that there is exactly one solution in the tube and that it cannot be one of the kind that the theorem has to exclude;
* `<tile>`: the classes are pairwise apart, there are 120 of them, and so the tile is closed (`closed`): no solution of the excluded kind lies in it, whatever T is.

Every test is integer arithmetic, checked by the kernel (`decide +kernel`).

## What stands where

* `data/tiles.tsv`: one row a tile: name, kind, numbers of the mass box, distance of the masses from its centre, half width, centre of the disc of s, square of its radius (all in units of 2^-30). Nothing else is needed: the solutions at s = 0 are written down in `program/lib/classes.py`.
* `program/make.py`: from the name to the row of the tile, then the two programs below.
* `program/tile.py` with `program/lib/classes.py`: follows each class from s = 0 to the centre of the disc by Newton steps (on an arc when the straight way meets a singular point), round a torus of 16 x 16 x 16 complex points about the tile, gets the polynomials by a Fourier transform, rounds them, widens the radii until the same integer test that Lean makes passes, and writes the texts.
* `program/rename.py` with `program/names.tsv`: brings imports and namespaces to the names of the final library.
* `program/lib/`: the equations, the integer arithmetic and the text parts, for the most part the same files as in `tiles-class-at-infinity`; `long_numbers.py` hands the packed polynomials, whole numbers of many thousand digits, to gmpy2.
* `program/newton.c`: the Newton steps in C, the same numbers as Python gives.
* `program/same_digits_241.c` with `same_digits.c`: length and square root of complex numbers, written from published formulas, with the last digits that glibc 2.41 gives (see below).

## Where the table comes from

The tiles were searched: a program laid discs of s along the places where the plain tiles of the covering fail and kept those that closed. The program here does not search again; the table is what the search found.

## Versions and the last digits

numpy 2.5.5, mpmath 1.3.0 and gmpy2 2.3.2 with Python 3.13.5 or 3.14.4. `make.sh` sets the processor kind for numpy and its linear algebra. The GNU C libraries 2.41 (Debian 13) and 2.43 do not agree in the last digit of the length and of the square root of a complex number; `make.sh` compiles `program/same_digits_241.c`, which computes them as 2.41 does, and lays it in front of the system's library. That needs a C compiler (`cc`). Without one the program runs too, slower, and with a newer C library some certificates get other last digits.

A tile takes three to six minutes on one processor with a C compiler; nearly all of it is the integer test, made for all 120 classes again until the radii hold.

All 80,976 files were written once on Debian 13 (Python 3.13.5, AMD processors with AVX-512) by this program, when it still held the part for the other 663 tiles, and compared: every one has the sum of our list. After that part had been taken out, a hundred tiles drawn by lot (1,400 files) were written again by this folder as it stands here: the same sums. The samples were written under another system too (glibc 2.43, Python 3.14.4): the same bytes.

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
