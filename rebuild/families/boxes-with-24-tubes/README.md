# Boxes with 24 tubes: twelve beside each of two roots (part of inputs 24 to 27)

275,380 Lean files, ten for each of 27,538 boxes. The name of a file holds the box; the programs here write its text from that name.

## What a file says

A box of three real parameters is given in one of five charts (`Tk`, `Vp`, `Vm`, `Sp`, `Sm`). For all points of the box the equations have twelve solutions beside each of two roots of a smaller system. For each root there are five files:

* `..RecV1`: the records, as whole numbers: for each of the twelve solutions a centre that follows the parameters, an approximate inverse, radii, and a test that excludes it; and the tube of the root itself.
* `..Ch0V1`, `..Ch1V1`: the kernel test `chunkBC` that the records are certified tubes over the whole box.
* `..Sep0V1`: the kernel test `sepRB` that the tubes are apart from each other.
* `..V1`: the join of all tests with the side conditions, theorem `boxOK`.

All tests are evaluated by the kernel (`decide +kernel`).

## How to make a file

    bash make.sh NPKSE.TkU11o128xm5o32x15o256x1o128x3o32x1o256r1RecV1 OUT

In the name `11o128` is 11/128 and `m5o32` is -5/32; the six fractions are the centre and the half widths of the box, `r1` or `r2` is the root. `program/make_text.py` finds start values at the centre of the box by Newton's method (`start/start_values.py`), builds the record for both roots (`records/`), and writes the ten texts (`texts/`). The record stays in `OUT/.records`, so the other nine texts of the box cost nothing more. The programs read nothing outside of this folder.

## The last digits

The centres and the approximate inverses are found in double precision, and their last digits stand in the texts. All of this arithmetic is in one C file, `program/tubes.c`, which does every step in a fixed order: Newton's method from the centre of the box to 1,728 points around it, a Fourier transform of length 12 in each letter, and the inverses at the same points. So the digits hang neither on the processor nor on a library, and no package is needed.

The records were first searched with numpy, whose library for matrices adds up in one order on processors with AVX-512 and in another one on processors with AVX2. `tubes.c` holds both, and `data/forms.tsv` names the one of every box: kinds `a` (9,775 boxes) and `b` (4,044) the order for AVX-512, kind `d` (13,719) the order for AVX2.

Before it is written, every record is put to the same exact tests as in Lean. They multiply polynomials with 165 whole coefficients, each packed into one number of 0.4 million bits. `program/products.c` multiplies the coefficients instead, which gives the same whole numbers some twenty times faster; where a coefficient would be too large for it, Python's own numbers do the step.

## Versions and time

Needed: Python 3 with its standard library (tried with 3.13.5 and 3.14.4) and a C compiler (`cc`, or the one named in `CC`) that knows 128-bit whole numbers, as gcc and clang do. The program compiles the two C files at the first start, into a folder of its own among the temporary files (or into the folder named in `TUBES_LIB`), then solves some small systems and stops with code 3 if the compiler or the C library of the machine changes a digit. A box takes about 40 processor seconds; some 300 processor hours for all.

Lean 4.35.0 and Mathlib at commit 56a005855ea1, options as in `MAP.tsv`.

## What was checked

All 27,538 boxes were made with this program and held against the texts of the proof: every one of the 275,380 files has the right sum (Python 3.13.5, the C files compiled by gcc 15.2, AMD processors). Twelve boxes from all five charts, of all three kinds, also came out the same when the processor was told to hide its AVX instructions and its fused multiply-add, that is, with the steps that an old processor takes.

The record in `OUT/.records` holds its own running time and is another file each time.

## What was changed in the programs for this release

Folders have neutral names and are found from the place of the program; notes to colleagues in the comments and in the descriptive fields of the data files are left out. The steps that numpy and python-flint did stand in `tubes.c`, `products.c` and `steps.py` now, with the same results; the start values are found by one short program in place of eight files.
