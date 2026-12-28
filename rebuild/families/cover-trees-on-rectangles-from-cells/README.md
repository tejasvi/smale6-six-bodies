# Cover trees on rectangles, from their cells

98,436 Lean files `H2CMXhrB3_*`. They stand below `H2bP2FinalV1` in input 35.

## What a file says

Over a rectangle in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. The files show that they do not: there is one number R so that every zero over the rectangle has norm at most R.

* `H2CMXhrB3_c<..>g<..>x<..>` (45 files), theorem `hR_window`: `HROut (QBox a b c d) U`, the statement above for the rectangle a <= x2 <= b, c <= x3 <= d; it holds for every set U, so no zero has to be left out;
* `.._c<number>` (1,437 files), theorem `leaf`: the same for one cell of the rectangle, from seven tests, one for each cone (`t8a`, `t8b`, `dp7`, `e5`, `e1`, `e2`, `e3`);
* `.._c<number>_<cone>_s<number>` (96,954 files): parts of the trees. A tree cuts the parallelogram of a cell in x2 and x3 - x2 until every part has a certificate, polynomials in the two parameters with whole coefficients in units of 2^-80; the theorems `tr_<number>_ok` say that the test `checkCover` answers yes, evaluated by the kernel.

## How the texts are made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. The data are `data/windows.tsv` (the 45 rectangles) and `data/cells.tsv.xz` (the 1,437 cells and the shape of their seven trees: L a certificate, X and T a cut), 47 KB in all. The certificates are not stored: `program/cones.py` computes them from the box of a leaf, `program/write_text.py` shares the trees out to files and writes the texts.

All of it is arithmetic with whole numbers but for the middle values of a certificate: the coefficients of inverses, square roots and cube roots are found in double precision, and in the cone `e3` the roots of a polynomial of degree 5 too: `numpy.roots`, Newton steps at 16 points of the box, a fit of degree 3 through them. The numbers found are rounded, and what is written after that follows exactly from the rounded ones. The matrix of the fit is stored with all its digits, and its product is written out step by step, so that the digits do not hang on the processor.

## Does the same text come out?

Yes. All 98,436 texts were written twice by this folder and compared with the published ones by SHA-256: every one is the same byte for byte, both times. The first run was made with Python 3.14, glibc 2.43 (Ubuntu's build for processors with fused multiply-add) and numpy set to compute as on a processor without AVX-512; the second by another hand on a plain Debian 13 (Python 3.13.5, glibc 2.41, numpy 2.5.3) and an AMD processor with AVX-512.

One thing hangs on the system: `abs()` and square roots of complex numbers, also inside `numpy.roots`, go through the function `hypot` of the C library. Our files were made with a C library that was built for processors with fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form); in the ordinary builds of Debian and Ubuntu, whatever their version, the last digit of `hypot` is another one now and then. Without a cure 89,034 of the texts come out otherwise on Debian 13. So the program tests first, with 300 numbers, which kind of library it has. If it is an ordinary one, it compiles the file `program/same_digits.c` (after the GNU C Library, LGPL-2.1-or-later) into a temporary folder, lays them in front of the library (`LD_PRELOAD`) and starts again; this needs a C compiler, gcc or clang. Without one it stops with a sentence and the code 3.

`numpy.roots` is the only call of numpy; numpy 2.5.3 was used for all, 2.5.4 tried on some. The kind of processor makes no difference: a hundred files by lot were written with five forms of the linear algebra inside numpy, from processors with SSE3 only up to those with AVX-512 (`OPENBLAS_CORETYPE` = Prescott, Nehalem, Sandybridge, Haswell, SkylakeX), and came out the same every time. With another build of numpy a root could have another last digit. The text is then another certificate for the same leaf, with the same names and statements.

## Where the shapes come from

A cell was cut at the middle, along x2 or x3 - x2 by a fixed rule, wherever no certificate was found; the shapes are what came out of that search. They were found again from the cells alone, and all of them were the same.

## Versions and time

Python 3 with numpy 2.5.3, on most systems also gcc or clang (see above); .1 to .5 seconds a file, `python3 -I -B program/write_text.py --cell N OUT` writes all files of a cell in some 5 seconds, all files take some 4 processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1. `Elab.async` is switched off in the files themselves. They read nothing but their imports and start no program.
