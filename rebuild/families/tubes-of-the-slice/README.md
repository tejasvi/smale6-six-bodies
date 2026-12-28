# Certified tubes of the slice, input 3: the program that writes them

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`, byte for byte the file of the proof. `bash make_many.sh NAMES OUT LANES` does it for many at once (`NAMES`: a file with module names, or the word `all`). All 32,411 modules of the family come out of the program.

## What a file says

A tube is one solution of the equations over a box in three real parameters. `SMT.C<class>F<cell>.<letter><number>` holds up to ten tubes of one cell on the face of the slice, `SMT.c<class><..>.<..>` up to 64 tubes at the seam. Each tube is a namespace of its own, `PK2.<tube>`, with

* the box: the three parameters as linear functions of a point of the cube [-1, 1]^3 (`pcs`); a centre for each of the six complex unknowns, a polynomial in that point of total degree at most 6, in 37,365 of the 490,087 tubes at most 8 (`cenSt`); an approximate inverse of the linear part, entries of degree at most 3, in 2,402 tubes at most 5 (`ySt`); twelve half widths, for the real and the imaginary parts of the unknowns (`radN`), and twelve smaller ones (`rinN`); all as whole numbers over a power of two;
* one test in integer arithmetic for the whole box at once, a parametric Krawczyk test, evaluated by the kernel (`check_row_rin`, `decide +kernel`);
* the theorem `tube`: at every point of the box exactly one solution of the six chart equations has all its real and imaginary parts within the half widths `radN` of the centres, and it keeps strictly inside;
* the theorem `loc`: every solution within the half widths `radN` is within the smaller ones `rinN` too.

The charts are the modules `PK2.Chart..` that a file imports.

## What the program does

`data/<part>.jsonl.xz` holds one line a module: the module (`m`), the edition of the writer (`e`), the kind of processor whose last digits it has (`s`), the head line (`h`) and its tubes (`t`): name, chart, centre and half widths of the box as fractions, the root found in the middle of the box with all its digits, four degrees. In eight lines a field `w` (112) stands: their numbers need more than the usual 96 bits. These lines are what the search for the tubes left behind; the search itself is not repeated here.

From box and root `program/kit/pk2fast_v3.py` makes the certificate anew: it solves the chart at a set of nodes of the box, fits the centres, inverts the linear part, chooses the radii, rounds to integers and repeats the test in whole numbers (`pk2k_v1.c`). `emit_lean1_v2dc.py` writes the four parts of a tube, `tubes.py` joins the tubes of a module and shares what all of them have in common. The equations of a chart stand in `program/rows` as straight-line programs. In edition 2 the half widths are enlarged by a rounding error, so that the box surely holds the fractions of the table. Edition 3, 1,745 modules of class 2, is edition 2 in a light form (`light` in `tubes.py`): the same names and statements, but the large test is proved by a faster check on the same data (modules `PKL`, `PKC`), and long numbers stand in hexadecimal.

## The same bytes on every processor

The certificate is made with floating point, and the files were written on four kinds of processors, whose last digits differ in four places: the constant matrices of the fit, which numpy computes a little differently on each of them; the length of the blocks in which its library adds up long products; the steps in which it solves small linear systems; and the product of complex arrays, which numpy fuses where the processor can. All four are fixed here (`kit/digits.py`): the matrices of the four kinds stand in `kit/fit_matrices.txt.xz`, `product.c` adds in blocks of a stated length, `fixed_solve.c` writes out the solves step by step, and `equations.c` the equations of a chart with their derivatives. Their fused steps (a b + c with one rounding) are the processor's own where it has them and written out exactly where it has not (`fused_exact.h`). The letter `s` in the table names the kind. So the bytes do not hang on the processor any more, and nothing has to be set.

Used: Python 3.13 and 3.14, numpy 2.5.3 and 2.2.6, a C compiler (`cc`, or `CC=clang bash make.sh ..`) for the four files that `make.sh` compiles at the first call. They are made for the machine on which it runs: if the folder moves to another one, delete `program/kit/*.so` first. `PYTHON=/path/to/python3 bash make.sh ..` chooses the Python. One thread a process.

## Time

On one core a file with ten tubes takes about 2 seconds, a file of the seam with fifty tubes about 5; one second of it is the start. All 32,411 files at once took 17 minutes with 64 processes on a busy machine; they do not depend on each other.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. Lean reads no other file while it compiles these modules. The program reads nothing but this folder (`INPUTS.tsv`: none).

## Compared

Every one of the 32,411 modules was written once by this program and its SHA-256 held against the list of the Lean sources: 32,411 of 32,411 the same. In that run numpy and its library worked as on a processor without AVX2 (they were set so, and a test before the run showed that they followed). 1,665 modules drawn by lot from every part, edition and kind came out the same on an Intel processor with AVX-512, with numpy 2.2.6 under Python 3.13, and once more with everything, the C files of this folder and the C library too, as on a processor without the fused step. The finished folder wrote all modules once more by `make_many.sh all` (38 GB of text), and the sums were taken from the written files: 32,411 of 32,411. Another hand called an earlier edition of the folder as a reader does, on 339 modules by lot: all the same.

## What does not repeat

The head comments name the program that wrote the file first and its maker; they are stored in the compiled files and were left as they are.
