# Tiles that move with the masses

A program with its table. It writes all 228,220 Lean files of the package `MmwT`: 207,399 files `MmwT_<place>_c<number>` with certificates, and 20,821 files `MmwT_<place>_f<number>`, which put the certificates over a tile together. 158 of the first kind are stored texts (`data/stored`), which `make.sh` hands out in the same way.

    bash make.sh MmwT_m01m07_m1_2x4_c12 OUT

writes `OUT/MmwT_m01m07_m1_2x4_c12.lean`. For many files:

    PROCESSES=16 COMPILED=LIB bash make.sh NAMES OUT

writes the files of all names in the file `NAMES` (one a line), sixteen parts at a time, and keeps the compiled C program in the folder `LIB`.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

At some places of the mass plane the first unknown of a solution moves so fast with the masses that a disc with a fixed centre would have to be tiny. Here the disc moves with the masses. A tile is the set of all masses m1, m2 and all s with

    2^30 m1 = c0 + c2 X0 + c3 X1
    2^30 m2 = c1 + c4 X0 + c5 X1
    2^30 s  = (c6 + i c7) + (c8 + i c9) X0 + (c10 + i c11) X1 + c12 X2,      |X0|, |X1|, |X2| <= 1,

thirteen integers c0 to c12 (`t_<n>` in a file). The third mass is 1 - m1 - m2, and s^2 = a - 1 for the square a of one unknown. `m01m07` in a name is the number of the mass box in both directions, `m` in front of a number: minus; the rest of the name is the place in it.

A file `_c` holds up to ten certificates. Each is about one of the 120 solutions over one tile:

* `R_<n>`: the chart in which the solution is written (`I` to `V`), and discs in which its unknowns stay;
* `h_<n>`: its five unknowns as polynomials of degree 6 in X0, X1, X2 with radii, an approximate inverse of the linear part as polynomials of degree 2 to 6, two lower bounds, and the bounds of the last inequality;
* `c_<n>`: one integer test of all these numbers, checked by the kernel (`decide +kernel`);
* `u_<n>`: what the test means (`UCertG`): for all masses and all s in the tile one solution has its unknowns in the discs of `R_<n>`, and it is not of the kind that the theorem has to exclude.

A file `_f` takes up to four groups. A group is a tile with 120 certificates over it or over larger tiles that contain it (`Cs_<n>`). `g_<n>` is one integer test: the tile lies in all those tiles, and the 120 solutions are pairwise apart. `w_<n>_<k>` is the result (`MmGlue1.Closed`): no solution of the excluded kind has its masses in this box and the square of its unknown in this disc, whatever T is.

## What stands where

* `program/make.py`: from the name to the row of the table, then the program below.
* `program/pieces.py`: computes the polynomials of a certificate: Newton steps from the start value to the middle of the tile and from there round a torus of 16 x 16 x 16 complex points, a Fourier transform, rounding; the same for the inverse of the linear part. Then it writes the text. It makes no test: radii, bounds and discs are numbers of the table, and the test is made by Lean.
* `program/closing.py`: writes a file `_f` from its numbers.
* `program/lib/`: the equations, Newton's method and the form in which numbers are packed.
* `program/newton.c`: the Newton steps in C, the same numbers as Python gives, five times faster. Without a C compiler the program runs too.
* `data/<box>.xz`: 37 files, one for each mass box. The first line (JSON) names the places with their numbers of files, and the arrays that follow, with shape and type; the bytes of each array lie apart (first all first bytes, then all second bytes, ..); the bytes 27, 64 and 46 are written as 27 49, 27 50 and 27 51. For each file: how many certificates it has (`count`). For each certificate: its number (`number`, as difference to the one before), chart, kind of the last inequality and level of rounding (`code` = chart + 5 (kind + 3 level)), its tile (`cell`, as difference, a row of `cells`), the radii of its discs (`discs`; `sixth` where the disc for the last inequality is another one, marked in `own`), radii, lower bounds and bounds (units of 2^-60), and the five unknowns near the middle of the tile (`start`, units of 2^-14).
* `sides` and `parts` in the same files: what the last digit of a floating point number would decide, see below.
* `data/closings/<box>.xz` (JSON): for each file `_f` its groups: number, the numbers of its certificates as runs, the number of the leaf of the search, the tile, a bound, and for every disc masses, half width and the numbers of the disc.
* `data/stored/<box>.xz`: the 158 stored texts of 14 boxes; the first line gives their names and lengths. In them some coefficients differ by more than the last digits explain; how they came about is not known.

## The last digits

Some of the rounded coefficients lie almost in the middle between two steps, so that the last digit of a floating point number decides; and where the exact value is zero, a part of the inverse is nothing but rounding noise, which our texts hold as it came. Both hang on the processor and on the numerical library of the search. So the table says for these numbers what our texts have: `sides` (0 down, 1 up) for a coefficient near the middle, `parts` for a whole part of noise. With that the texts are the same on every processor that was tried.

All 228,220 files were written once by this folder on AMD processors with AVX-512 (Debian 13, Python 3.13.5), without any setting for the processor, and compared: every one has the sum of our list. 350 of them were written again with everything newer than SSE3 switched off in numpy and its linear algebra, and once more without the C part (Python 3.14.4): the same bytes each time.

## Where the numbers come from

They were searched: a program followed the solutions over a place, chose the direction in which the disc moves, widened radii until the integer test held, and halved the tile when it did not. The program here does not search again; the table is what the search found.

## Versions

Python 3.13.5 or 3.14.4 with numpy 2.5.5; nothing else. A file takes about half a second on one processor with a C compiler, three seconds without one; the start takes one to three seconds. The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
