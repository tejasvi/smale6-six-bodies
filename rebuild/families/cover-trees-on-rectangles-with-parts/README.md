# Cover trees on 59 rectangles, the large files in parts

46,662 Lean files `H2CMXe3r4_*`. They stand below `H2bP2FinalV1` in input 35. The folder `cover-trees-on-rectangles-from-cells` has files of the same kind for other rectangles.

## What a file says

Over a rectangle in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. The files show that they do not: there is one number R so that every zero over the rectangle has norm at most R.

* `H2CMXe3r4_c<..>t<..>` (59 files), theorem `hR_window`: `HROut (QBox a b c d) U`, the statement above for the rectangle a <= x2 <= b, c <= x3 <= d. It holds for every set U, so no zero has to be left out;
* `.._c<number>` (1,699 files), theorem `leaf`: the same for one cell of the rectangle, from seven tests, one for each cone (`t8a`, `t8b`, `dp7`, `e5`, `e1`, `e2`, `e3`);
* `.._c<number>_<cone>_s<number>` (12,913 files): the trees. A tree cuts the parallelogram of a cell in x2 and x3 - x2 until every part has a certificate, polynomials in the two parameters with whole coefficients in units of 2^-80. The theorems `tr_<number>_ok` say that the test `checkCover` answers yes, evaluated by the kernel;
* `.._e3_s<number>_p<number>` (31,991 files): a file of the cone `e3` with up to 120 certificates was too much for the kernel in one go, so it was divided into parts of at most six certificates. The file `.._e3_s<number>` then only takes its theorems over from its parts.

## How the texts are made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`, `bash make_many.sh NAMES OUT` many at a time. The data are `data/windows.tsv` (the 59 rectangles) and `data/cells.tsv.xz` (the 1,699 cells and the shape of their seven trees: L a certificate, X and T a cut). `data/not_parted.txt` names the files that stand undivided because they had been compiled before the others were divided, `data/heads.tsv` has three lines of comment as they stand in the published files. The certificates are not stored: `program/cones.py` computes them from the box of a leaf, `program/write_text.py` shares the trees out to files and writes the texts.

All of it is arithmetic with whole numbers but for the places where a first guess is needed: a square root, a cube root, an inverse, and in the cone `e3` the five roots of a polynomial of degree 5, followed by Newton steps at 16 points of the box and a fit of degree 3 through them. These are double precision numbers; they are rounded, and what is written after that follows exactly from the rounded ones. Nothing about them has to be believed: with a wrong number the kernel refuses the test.

The published numbers were made with numpy. `program/plain_numbers.py` writes the steps of numpy and of the C library out one by one (the eigenvalues that `numpy.roots` takes, its division, `cmath.sqrt` and `abs`; two functions of the C library stand in `program/from_glibc.py`, under its licence LGPL-2.1-or-later), so the last digits do not hang on numpy, on the C library or on the kind of processor, as long as it is an x86-64 one with AVX2 and a fused multiply-add (since about 2013).

## Does the same text come out?

Yes. All 46,662 texts were written by this folder with the Python 3.13.5 of Debian 13 (C library glibc 2.41, no numpy installed) and compared with the list of the Lean sources by SHA-256: every one is the same byte for byte.

## Where the shapes come from

A cell was cut at the middle, along x2 or x3 - x2 by a fixed rule, wherever no certificate was found; the shapes are what came out of that search (`solve_par_tree` in `program/cones.py`). They were found again from the cells alone. The cells themselves are cut from the rectangles in the same way: at the middle, until all seven trees close.

## Versions and time

Python 3, standard library only, tried with 3.13.5 and 3.14.4 (3.13 or newer has `math.fma`; with an older one the program computes it exactly, more slowly). A file takes a fraction of a second, all of them together about two processor hours (`LANES=<n>` in front of `make_many.sh` sets how many cells are written side by side). Lean 4.35.0, Mathlib at commit 56a005855ea1, `--threads=1 -DElab.async=false`. The program reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these.
