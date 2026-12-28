# Boxes with 216 solutions: 42,409 files

One program writes 42,223 Lean files `PTMBoxV4.k<L>_<i>_<j>`, 38 GB of text out of 90 MB. 186 files of the same kind come as texts (`texts.list`).

## What such a file says

The masses are 1 - m1 - m2, m1, m2 in the square with centre (i, j) / 2^L and half width 1 / 2^L. At such masses the program follows 216 solutions of the leading equations, 108 for each of the two roots u with positive imaginary part of an equation of degree four. The file holds 216 records: a polynomial of degree 8 in the masses for every coordinate, the radius of a tube around it, an approximate inverse, and the numbers of a test that excludes the solution. Lean's kernel computes in whole numbers at scale 2^60 (theorem `ok : BoxOK BX D`):

* every tube holds a solution at every mass of the square (Krawczyk's test),
* the solution in every tube is excluded by one of five tests,
* no two tubes of a group meet.

The files stand below `D3C2PPC.T6l.C<number>`, which cover the whole square of masses with these boxes.

## Use

    bash make.sh PTMBoxV4.k16_17863_18933 OUT      one file, some 20 seconds
    bash make.sh LIST OUT 64                       all modules named in the file LIST with 64 processes

All files take some 170 processor hours. `PYTHON=...` chooses the interpreter. Needed: Python 3 with numpy (2.5.3 was tried), a C compiler for a 64 bit system (gcc or clang), zstd.

## The same bytes on every machine since about 2013

The polynomials are fitted in ordinary floating point: a discrete Fourier sum, linear systems and inverses of 5 x 5 matrices. The last digits of the printed numbers depend on the order of the operations, and a matrix library chooses the order by the processor. So the program does the linear systems and inverses itself, every operation in one fixed order (`program/linear.c`), and takes the absolute value of a complex number from `program/same_digits.c`, because C libraries differ in its last bit. `make.sh` compiles both, and `program/product.c`: the product of two of the packed polynomials in whole numbers, four fifths of all the work, done in C. It gives the same whole numbers as the lines in Python (`mul_long` in `program/exact.py`), or no answer when a number is too large for it; then the lines in Python run.

Tried, always the same bytes: the whole family on AMD Zen 4 with Python 3.14.4, numpy 2.5.3 and glibc 2.43; six boxes of all depths in a bare Debian 13 (Python 3.13.5, gcc 14.2, glibc 2.41), on AMD Zen 4 and on Intel Sapphire Rapids; three boxes on AMD with AVX-512 switched off in numpy. One condition stays: numpy multiplies complex numbers with the fused multiply-add of the processor. A processor without it (before about 2013) gives a file with other last digits; it passes the same test, but it is not the file of the proof.

## Data

* `data/boxes.tsv`: for every box the number of its seed, the level of the box where its search began, and which of two drivers ran it.
* `data/seeds.tsv`, `data/seeds.bin.zst`: 5,490 seeds. A seed is a finished box; the table keeps the 216 solutions at its centre (five complex numbers each) and the two roots u, as pairs of doubles.
* `data/library/`: the four Lean files of the library from which the program reads the equations. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

A search went down a halving grid: a box that failed was halved, and its four parts began from its solutions. The first box of a search began from the nearest finished box. Newton's method finds the same solutions from any near beginning, but the last digit of a double depends on the way. So the program walks the same way: from the seed to the first box, then down to the box itself. The table of beginnings was made from the records of the searches. For 186 boxes it has none: 179 come from an older writer whose beginnings are not known, and for 7 no recorded beginning gives the published last digits.

## Same bytes

Every one of the 42,223 files was written once by this folder, eight boxes a call of `make.sh`, and has the listed SHA-256; 168 processor hours. The program holds every file that it writes against `data/sums.xz`, says `NOT THE PUBLISHED TEXT` and ends with code 1 when the sum is another one (tried with one changed number in `data/boxes.tsv`).

The head comment `/-! .. -/` of a file names its first maker and program. Lean stores it in the compiled file, so it stays as it is.

## Lean

Lean 4.35.0, option `-j 1` (the files themselves say `Elab.async false`). A file takes some four minutes and 4 GB. Lean reads nothing but the imported files.
