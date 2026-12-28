# Cover trees on rectangles, all other families

194,611 Lean files `H2CMX*`: all families of that name but `H2CMXhrB3` (folder `cover-trees-on-rectangles-from-cells`) and `H2CMXe3r4` (folder `cover-trees-on-rectangles-with-parts`). They stand below `H2bP2FinalV1` in input 35.

## What a file says

Over a rectangle in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. The files show that they do not: there is one number R so that every zero over the rectangle has norm at most R.

* `H2CMX<family>_<rectangle>` (4,153 files), theorem `hR_window`: `HROut (QBox a b c d) U`, the statement above for the rectangle a <= x2 <= b, c <= x3 <= d; it holds for every set U, so no zero has to be left out;
* `.._c<number>` (16,658 files), theorem `leaf`: the same for one cell of the rectangle, from seven tests, one for each cone (`t8a`, `t8b`, `dp7`, `e5`, `e1`, `e2`, `e3`);
* `.._c<number>_<cone>_s<number>` (173,010 files): parts of the trees. A tree cuts the parallelogram of a cell in x2 and x3 - x2 until every part has a certificate, polynomials in the two parameters with whole coefficients in units of 2^-80; the theorems `tr_<number>_ok` say that the test `checkCover` answers yes, evaluated by the kernel;
* 790 files of other kinds (rectangles that are put together in another way, or outside a set U that has to contain a given piece, and earlier files that hold all trees of a rectangle at once). These are not computed; they stand in `data/kept.xz` as they are.

## How the texts are made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. The data are `data/windows.tsv.xz` (the rectangles) and `data/cells.tsv.xz` (the cells and the shape of their seven trees: L a certificate, X and T a cut), 1.1 MB in all, most of it the first digits of the sums. The certificates are not stored: `program/cones.py` computes them from the box of a leaf, `program/write_text.py` shares the trees out to files and writes the texts.

All of it is arithmetic with whole numbers but for one place. In the cone `e3` the roots of a polynomial of degree 5 are found in double precision, followed by Newton steps at 16 points of the box and a fit of degree 3 through them. The fitted numbers are rounded, and what is written after that follows exactly from the rounded ones. Every one of these steps is written out in `program/plain_numbers.py` and `program/cones.py` (square root, absolute value, quotient, the roots of a polynomial), so that the digits do not hang on a library or on the processor. They follow free libraries step by step, whose notices stand in the heads of these files; the two functions after the GNU C Library stand in `program/from_glibc.py` under its licence, LGPL-2.1-or-later. The matrix of the fit has other last digits on the two kinds of processors on which the files were made; both are stored, and the table says for each file which one was in use (1,777 files have the second).

## Does the same text come out?

Yes. All 194,611 texts were written by this folder and compared with ours by SHA-256: every one is the same byte for byte, but for the comments named in the next paragraph. This run was made with the Python of a plain Debian 13 (3.13.5). The program holds every text that it computes against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

**Neutral head.** In 204 of the 790 kept texts a comment named a folder of ours. There the comment is neutral, with the same number of lines; nothing else is changed. `data/new_sums.tsv` has for each of them the SHA-256 of the text as it stands here and of the text as it was compiled. In 203 it is a plain comment, which Lean does not store; in one (`H2CMXhrRP_d162021D33s2`) Lean keeps the comment in the compiled file.

## Where the shapes come from

A cell was cut at the middle, along x2 or x3 - x2 by a fixed rule, wherever no certificate was found; the shapes are what came out of that search. They were read out of the texts.

## Versions and time

Python 3.8 or later with its standard library, nothing else. Some .1 seconds a file; `python3 -I -B program/write_text.py --cell N OUT` writes all files of a cell, all files took less than six processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1. `Elab.async` is switched off in the files themselves. They read nothing but their imports and start no program.
