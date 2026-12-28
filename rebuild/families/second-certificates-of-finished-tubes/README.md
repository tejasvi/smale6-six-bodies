# Second certificates of finished tubes

A program that writes 33,020 Lean files of the packages `KTSR0` and `SR0` byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 4 GB, the tables here 0.8 GB. The reason is the way in which these files write a polynomial. The centre of a tube and the inverse of the Jacobian are polynomials in three parameters with integer coefficients a_0, a_1, .., and each stands in the Lean text as one integer

    a_0 + a_1 2^96 + a_2 2^192 + ..        (a_i twice the coefficient, plus 1 for a minus sign)

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Many of the 96 binary digits of a place are not used, and in decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to such tables. It is here so that the tables can be understood; a reader does not need it.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of about 70 texts.

## What a file says

One file is one tube. Six equations in six complex unknowns depend on three real parameters, and the file has an exact box of these parameters (`pcs`), a polynomial centre (`cenSt`), an approximate inverse (`ySt`), outer and inner radii (`radN`, `rinN`).

* Theorem `check_row_rin`: the kernel computes the test of the tube with integers and it answers yes.
* Theorem `tube`: for all parameters of the box there is a solution inside the tube, and no second one.
* Theorem `loc`: every solution in the tube lies even in the smaller tube with the inner radii.

The head of a text names the finished tube whose second certificate it is, and the part of its box: halved k times in each direction, n says which piece. The files above replace the finished tube by these sharper ones.

## Where the numbers come from

A search in floating point: Newton's method for the solution at many points of the box, a fit of polynomials, radii with which the exact integer test passes. The start value came from the certificate of the finished tube. The texts hold what was found. The proof uses the integers and the test, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about half a second, because its whole block is read; all of them less than one hour of one processor.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file.

## What does not repeat to the byte

Nothing. All 33,020 texts were read back out of the tables, by the reader of this program and by a second one that shares no code with it, and compared with the list of the Lean sources: 33,020 of 33,020 have the listed SHA-256.
