# Boxes with one zero beside a double curve

Program for the 12,575 files `EPBT.SK<curve><p or m>.t<number>`. Every text comes out byte for byte.

## What such a file says

The equations are ten polynomial equations in ten complex unknowns with three real parameters. Along three curves of parameters (`K0252`, `K0259`, `K0261`) two zeros of the system come together. Beside such a curve the parameters are written in other coordinates (u, v, s), in which each of the two zeros is a smooth function; there are two such charts for every curve, `p` and `m`.

One file holds one small box of (u, v, s) and one of the two zeros, `A` or `B`. Its numbers are the ten coordinates of the zero as polynomials in the three parameters, an approximate inverse of the derivative, and for the real and the imaginary part of each unknown an outer and an inner radius. The theorem `ok0` says that the test `chk` on these numbers answers yes; the kernel computes it. What follows from it is proved in the packages `EPBX` (`tube_of_chk`, `loc_of_chk`) and `EPBK`: over every point of the box there is exactly one zero whose real and imaginary parts differ from those of the polynomials by no more than the outer radii, and it lies within the inner ones.

## How a text is made

    bash make.sh EPBT.SK0261p.t1500 OUT

writes `OUT/EPBT/SK0261p/t1500.lean`. `bash make.sh all OUT 8` writes all 12,575 texts with eight processes. The first call compiles four small C files into `OUT/.tools/library.so`.

* `data/charts.json`: the ten equations of the six charts, each as a straight-line program of about 426 steps.
* `data/tubes_SK<curve><sign>.tsv`: one line a file: number, zero, centre of the box, half widths, the four degrees of the test, and the zero at the centre (ten complex numbers with all digits; they came from an earlier search along the curves).
* `program/certificate.py` follows the zero over the box with Newton steps, fits the polynomials, takes the inverse of the derivative and chooses the radii. The numbers of the test itself are computed with integers by `program/row_norms.c`, in the same way as in Lean.
* `program/digits.py` with `product.c`, `solves.c` and `equations.c` takes every step whose last digit would hang on the processor in a fixed order (see below), `data/fit_matrices.txt.xz` holds the constant matrices of the fit.
* `program/make_text.py` writes the text.
* `data/head.txt`: the comment that stands in every text. It is stored in the compiled file, so it stays as it was.

## What is needed

Python 3 with numpy and a C compiler (gcc or clang; `row_norms.c` uses integers of 128 bits). No setting and no special processor.

The numbers of a certificate are rounded to 2^-64, so the last digits of the double precision before show in the text. The files were first made on AMD processors with AVX-512. With numpy alone the last digits would hang on the processor in four places: the constant matrices of the fit, the length of the blocks in which numpy's library adds up long products, the steps in which it solves small linear systems, and the product of complex arrays. This program fixes all four, so every processor writes the same texts: the matrices are stored, and the three others are written out step by step in C. The fused step (a b + c with one rounding) is the processor's own where it has one and written out exactly where it has not (`fused_exact.h`).

The files that read these numbers (`EPBU`, `EKX1`, `EPBY`, `EPBF`) need the texts exactly as they are.

## Time and test

About one second a text, with .3 GB of memory. All 12,575 texts were written again by this folder (`make.sh all` with 64 processes on a busy machine: three minutes, 7.3 GB) and compared with the SHA-256 list of the Lean sources: 12,575 of 12,575 the same.

An empty Debian 13 with nothing but this folder, its own gcc 14.2 and Python 3.13, and numpy 2.5.3: 243 of 243 texts drawn by lot the same. As on a processor without AVX and without the fused step (the C library, numpy and the C files set so): 72 of 72, from all six charts and all degrees of the test; the same 72 with numpy 2.5.4: 72 of 72.

Where there is no compiler, a finished library of the four C files (`program/row_norms.c`, `product.c`, `solves.c`, `equations.c`) can be named in the variable `LIBRARY`; `PYTHON` names another Python, `CC` another compiler.

## What the program reads

Only this folder: no text or table of another folder (`INPUTS.tsv`: none).

## What Lean reads while it compiles such a file

Only the imported modules.

## The other files of the package

The package `EPBT` has 221 more files (`q<number>A`, `q<number>B`, `c..`, `d..`), boxes round single test values of the parameters whose centres were computed with 240 bits. They stand as texts in the folder `boxes-with-one-zero-at-test-masses`.
