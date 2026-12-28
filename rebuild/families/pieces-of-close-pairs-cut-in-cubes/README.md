# Pieces of curves of close pairs of solutions, cut in cubes (input 3)

A program with stored texts, grade A: it writes the same text byte for byte. 10,330 Lean files, the modules `H17UV.<name>`: 632 pieces, their 492 base files (name with `B` at the end) and 9,206 parts (`C0`, `C1`, ..). As texts they have 7.3 GB; this folder has 201 MB.

    bash make.sh H17UV.V10_m6_9_L900_012_P790158C0 OUT

writes `OUT/H17UV/V10_m6_9_L900_012_P790158C0.lean`. The folder reads nothing from outside of it.

## What such files say

Two solutions of the equations lie so close together that they are certified as a pair: over a small box in three real parameters (the first two numbers in the name of the tube, a number of the slab, and the piece `P..`) the sum and the product of the two are followed by polynomials with radii.

* The base file (`..B`) proves that the pair lies there for the whole piece (`tube`), and gives the thirteen lists `LS..` with errors `eps..`: polynomials in the parameters and in the place of a member of the pair, in the coordinates Re Y, Im Y and one parameter.
* A part (`..C<k>`) cuts some of the places in cubes. On a cube either no member of the pair lies there (`outKS`), or both signs of a member are closed (`near`): the nine numbers that the end equations need are given as polynomials of degree 5 (`ys`), Lean checks that they enclose the numbers of the cube (`cubeK`), and that a member with such numbers is no end, because a mass is not positive, or by the end equations themselves (`EKNN.N9`, multipliers `Q..`).
* The file of the piece puts the parts together. Its theorem `kill`: for all masses, neither member of the pair is an end of the kind that the place asks for, over the whole piece. Its premise `hD` says that the ends in question have their masses in the window of that place.

## What the program does

Nearly all of the bytes of these texts are numbers that follow from others in them. The stored texts (`data/t/`) have a mark in their place:

* «y»: the nine lists of a cube. `program/cubes.py` computes them from the lists `LS..` of the piece and the cube, which stands in the theorem `near` that follows. 147,657 places; 21,713 lists of another form, in 252 files of ten pieces, are stored.
* «g n s»: the leaf on nine numbers with multipliers, definitions and theorems `C<n>A..`, `C<n>B..`. `program/general.py` and `program/leaf/` compute it from the same nine numbers with numpy and scipy (least squares and linear programs). 31,476 places; 8,354 leaves of other kinds or other editions are stored.

`program/fill.py` puts the numbers back, `program/write_one.py` finds the stored text, compares the SHA-256 of the result with the published one, and writes nothing if it differs. The programs are not trusted: Lean computes every bound again.

`data/index.tsv.xz` has a line for each module: name, first 16 digits of the SHA-256 of its text, pack, first byte and length of the stored text.

## Versions and processors

Python 3 with numpy 2.5.3 and scipy 1.18.1 (the wheels for x86-64 from the Python Package Index, with the OpenBLAS that they bring along) and a C compiler (`cc`, or the one named in `CC`). Tried: Python 3.14.4 with the GNU C library 2.43, and Python 3.13.5 with the C library 2.41 of Debian 13.

numpy takes the length of a complex number from the C library, and from one version to the next it can differ in its last digit. So `make.sh` builds `program/same_digits.c`, which has the lengths of version 2.43, once for each `OUT` (into `OUT/.lengths`) and lays it in front of Python with `LD_PRELOAD`. Without a C compiler it says so and goes on; with another C library than 2.43 about one file in four then does not come out, and the program writes nothing and ends with code 1. The 6,929 files without leaves «g» do not depend on it.

A leaf «g» has the last digits of the matrix library under which it was made: `fill.py` sets its form, `Haswell` (AVX2; 863 files) or `SkylakeX` (AVX-512; 2,538 files). So those 2,538 files need a processor with AVX-512. All other files, 7,792, are written on every x86-64 processor with AVX2.

`PYTHON=<path> bash make.sh ..` uses another Python than `python3`.

Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`. While it compiles such a file, Lean reads nothing but the imported modules.

## Time

One thread and about 200 MB of memory a file. Measured on a busy machine: half of the files 2 seconds or less, nine of ten 13 seconds or less, the longest 131 seconds; all 10,330 together 17 processor hours.

## What was compared

All 10,330 files were written twice by this folder's `make.sh`, on machines with AMD processors that have AVX-512: with Python 3.14.4 and the C library 2.43 of Ubuntu 26.04, and in a bare Debian 13 with Python 3.13.5 and the C library 2.41. The SHA-256 of each was held against the published list: all are the same, both times. Two files lie in `samples/`.

## Changes against the makers' programs

`program/cubes.py` and `program/fill.py` were written for this folder after the makers' program. The files in `program/leaf/` are theirs; comments were taken out and fixed paths replaced. The first comment of every text names a maker and an earlier program; it is part of the published texts and stays.
