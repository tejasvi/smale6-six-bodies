# Tubes on parts of a box, their records, passages and leaves

A program that writes 14,239 Lean files of the package `C7P` byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take about 1.5 GB, the tables here 0.5 GB. The reason is the way in which these files write a polynomial. The centre of a tube and the inverse of the Jacobian are polynomials in three parameters with integer coefficients a_0, a_1, .., and each stands in the Lean text as one integer

    a_0 + a_1 2^96 + a_2 2^192 + ..        (a_i twice the coefficient, plus 1 for a minus sign)

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Many of the 96 binary digits of a place are not used, and in decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to such tables. It is here so that the tables can be understood; a reader does not need it.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of about 70 texts.

## What a file says

Seven equations in seven complex unknowns depend on three real parameters. A finished tube holds one solution for all parameters of a box. Where it is too wide for a leaf, new certificates are made on parts of its box.

* `C7P.T..` (10,232 files): one tube on one part. Theorem `check_row_rin`: the kernel computes the test of the tube with integers and it answers yes. Theorem `tube`: for all parameters of the part there is a solution inside the tube, and no second one. Theorem `loc`: every solution in the tube lies even in the smaller tube with the inner radii.
* `C7P.R..` (247 files): the tubes on the parts of one box as records, for the files that read them.
* `C7P.J..` (2,210 files): passage from the finished tube to its certificates on parts of the box.
* `C7P.L..` (1,550 files): closing leaves of one side of a finished tube, on named parts and certificates; at each leaf a sign test or a cone test, computed by the kernel. The statement (`RLF1.LeafCloseDXrG`): no end of a curve of solutions has its block in the part, in the sign class k (one of the three mixed ones) and with 19 m0 <= m4, apart from the kinds that other files treat.

## Where the numbers come from

A search in floating point: Newton's method for the solution at many points of the part, one correction step with exact residuals, a fit of polynomials, radii with which the exact integer test passes; and a tree of halvings in which a new certificate was made where the old one was too wide. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about half a second, because its whole block is read; all of them less than one hour of one processor.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file.

## What does not repeat to the byte

Nothing. All 14,239 texts were read back out of the tables, by the reader of this program and by a second one that shares no code with it, and compared with the list of the Lean sources: 14,239 of 14,239 have the listed SHA-256.
