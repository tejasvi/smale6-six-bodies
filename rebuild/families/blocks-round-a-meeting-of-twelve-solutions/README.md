# Blocks around a value of T where twelve solutions come together

A program with its table. It writes all 272,681 Lean files of the package `GrpData`: 33,669 blocks. For 134 of them the start values of the search are not here, or none of those that are here led to the same last digits; their 1,081 files are stored texts (`data/stored.xz`), which `make.sh` hands out in the same way.

    bash make.sh GrpData_Fm29p13_0_cz0_21 OUT

writes all files of this block, `OUT/GrpData_Fm29p13_0_cz0_21_base.lean`, `.._x0.lean` to `.._x5.lean` and `OUT/GrpData_Fm29p13_0_cz0_21.lean`; the name of any file of a block will do. For many files:

    PROCESSES=16 COMPILED=LIB bash make.sh NAMES OUT

writes the blocks of all names in the file `NAMES` (one a line), sixteen at a time, and keeps the compiled C programs in the folder `LIB`.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

The two free masses run through a box; `m13p10` in a name is its number in both directions, `m` in front of a number: minus. For masses in this box the seven equations have 120 solutions that depend on a third parameter T. Near one value T* twelve of them run into one another. The usual certificate, one disc for each solution, fails there. A block covers a small interval of T around T* in coordinates that are blown up at that point, for all twelve at once (in a few blocks for ten or eleven of them). It has eight files, a few have up to thirteen:

* `<block>_base`: the constants of the cell, in units of 2^-30: centre and half width of the masses, centre and half width of T, and rectangles for the auxiliary quantities;
* `<block>_x0`, `<block>_x1`, ..: two solutions each, or one. For the solution with number i: `xi_cen`, its seven unknowns as polynomials of degree 6 in the two masses and T; `xi_Y`, an approximate inverse of the linear part, polynomials of degree 3; its radii; `mvi`, two discs that belong to it; `Ti_0`, ..: a tree of pieces of the cell with, for each piece, the inequality that excludes the solution there. The theorems `x0_ok`, `x1_ok`, .. say that the integer tests of the solution and of its tree pass;
* `<block>`: the list of pairs with, for each, a coordinate in which the two solutions are apart (`sep_ok`), and the theorem `E_ok` that the files above use.

Every test is integer arithmetic, checked by the kernel (`decide +kernel`).

## What stands where

* `program/make.py`: from the name to the row of the block in the table, then the two programs below.
* `program/block.py`: follows each solution by Newton steps from its start value to the cell and round a torus of 20 x 20 x 20 complex points about it, gets the polynomials by a Fourier transform, rounds them, widens the radii until the same integer test that Lean makes passes, looks for the tree of pieces, and writes the texts.
* `program/rename.py` with `program/names.tsv`: brings imports and namespaces to the names of the final library.
* `program/lib/`: the equations, the integer arithmetic and the text parts, for the most part the same files as in `tiles-class-at-infinity`; `long_numbers.py` hands the packed polynomials, whole numbers of many thousand digits, to gmpy2.
* `program/newton.c`: the Newton steps in C (eight points at a time), the same numbers as Python gives.
* `program/same_digits_241.c` with `same_digits.c`: length and square root of complex numbers, written from published formulas, with the last digits that glibc 2.41 gives (see below).
* `data/blocks.tsv.xz`: one row a block: name, mass box, root, labels of the solutions that meet, row of the start values, interval of T, half width of the masses and distance of their centre from the centre of the box (units of 2^-30), form.
* `data/start.npz.xz`: for each row of start values T, the square of the first unknown, and for each solution two unknowns and three more numbers at this T. These are floating point numbers; nothing depends on their correctness, a wrong one would only make the program fail.
* `data/stored.xz`: the stored texts; the first line gives their names and lengths.

The form is a word of letters: `m`, the discs of a solution move with the cell; `e` and `h`, further inequalities are tried on a piece; `x`, none of these; `1` and `2`, two older forms of the texts (one inequality for the whole cell; pieces without the inequalities that use the fifth body).

## Where the table comes from

The blocks were searched: a driver took a mass box, asked for the largest interval of T around T* on which all twelve solutions have a certificate, and halved the masses when there was none; later runs filled the parts of the mass plane that were still open. The letters in the names (`F`, `T`, `W`, `V`, `N`, `K`, `E` and those behind the number of the root) are these runs. The program here does not search again; the table is what the search found.

## Versions and the last digits

numpy 2.5.5, mpmath 1.3.0 and gmpy2 2.3.2 with Python 3.13.5 or 3.14.4. `make.sh` sets the processor kind for numpy and its linear algebra. The GNU C libraries 2.41 (Debian 13) and 2.43 do not agree in the last digit of the length and of the square root of a complex number; `make.sh` compiles `program/same_digits_241.c`, which computes them as 2.41 does, and lays it in front of the system's library. That needs a C compiler (`cc`). Without one the program runs too, slower, and with a newer C library some certificates get other last digits. The last digit of T in `data/start.npz.xz` matters as well: it is the third power of a rounded number, computed in one step.

A block takes half a minute to a minute on one processor with a C compiler.

All 272,681 files were written once by this folder on Debian 13 (Python 3.13.5, AMD processors with AVX-512) and compared: every one has the sum of our list. Fifteen blocks were written again under another system (glibc 2.43, Python 3.14.4): the same bytes.

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
