# Boxes with both zeros of a fold

One program writes two packages of input 33: the certificates `PCCNFB.F2L.<box>` and their fast tests `PCCNFBL.<box>L`. Near a *fold* of the zero set two solutions of the equations come together and vanish, so both are followed at once: a chart has three real parameters (`dl` across the fold, two along it), the two solutions are `c + h v` and `c - h v` with `h^2 = D`, and the unknowns are twenty complex numbers: the ten of `c`, nine of `v` (one of its entries is fixed) and `D`. For one box of the three parameters a file holds a polynomial centre, an approximate inverse of the linear part and radii, all as integers, and Lean checks one test over the whole box (`row_ok`).

## How it is called

    bash make.sh PCCNFB.F2L.TH1b076 OUT

writes `OUT/PCCNFB/F2L/TH1b076.lean`. A box is `T<chart>b<number>` or `RCF12<code>b<number>`; `data/families.tsv` says which chart and which lists of boxes stand behind a code. It needs a C compiler (`gcc` or `clang`) and `python3` with `numpy` (tried with Python 3.13.5 and 3.14.4, numpy 2.5.3 and 2.5.5), and it reads nothing from outside this folder. About a second a file, four with the compiling. Many files at once, without a new start for each: compile the four C files of `program/kit/` once (the line stands in `make.sh`), name their folder in the environment variable `KIT_LIB` and `pk2k_v3.so` in `PK2K`, and call `python3 program/write_box_files.py OUT @LIST` with one module a line; with `-` in place of `OUT` it prints only name and SHA-256.

* `program/write_box_files.py`: reads the line of the box, solves for the zero at the centre (Newton), fits the polynomials at Chebyshev points, rounds them to integers, makes the exact test and writes the text. Older boxes (`data/one_step.list`) have the same certificate with the test inside of the file itself.
* `program/kit/`: the polynomial and interval arithmetic in integers, the same that Lean makes, in Python and (`pk2k_v3.c`) in C; `digits.py` with `linear.c`, `product.c`, `equations.c` and `fit_matrices.txt.xz`: every step in floating point whose last digit would otherwise depend on the processor, see below.
* `data/charts/`: the equations of every chart as straight-line programs; `rows_fbn_*` the chart, `rows_fb2_*` its form with both zeros at once.
* `data/boxes/`: the boxes: centre, half widths, degrees, and an approximate zero (`x`). They were searched: a box whose test fails is halved along one axis.
* `data/turned.tsv`: boxes whose approximate zero is taken with the other sign of `h`.
* `data/forms.tsv`: with the digits of which kind of processor a box was made, see below.

## The last digits

The fitted polynomials are floating-point numbers. They were computed with numpy, whose last digits hang on the processor: its library (OpenBLAS) chooses its kernels by the processor and cuts large matrix products into blocks by the size of the cache. The boxes were made on three kinds of processors, `data/forms.tsv` says which: `amd512` and `intel512` (AMD and Intel with AVX-512) and `avx2` (without AVX-512).

This program does not leave these digits to numpy. `digits.py` takes the constant matrices of the fit from a table (one for each kind), adds long sums in blocks of the length that belongs to the kind, evaluates the equations with their derivatives in a fixed order (`equations.c`), and solves the linear systems step by step in the order of that library (`linear.c`: complex systems with 20 and real ones with 40 rows). So every processor gives the published bytes of all three kinds, without any setting and with any version of numpy.

Whole run on one machine (an AMD processor of the kind Zen 4): 41,226 files, all with the published SHA-256, 27,093 of the kind `intel512`, 6,659 `amd512`, 7,474 `avx2`; samples of all three kinds on an Intel processor with AVX-512, on the AMD processor with AVX-512 and then with AVX2 as well switched off for numpy, and in a bare Debian 13 with its own compiler, C library and Python: the same bytes. For 676 more files (351 boxes) the list of boxes is lost or older; they go out as texts (`texts.list`, together with the programs of the charts for the fast test).

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1; compiled with `--threads=1 -DElab.async=false`.
