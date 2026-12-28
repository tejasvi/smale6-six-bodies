# Far pieces of the corner cover

A program that writes 22,119 Lean files of the package `NPFR` byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 4.3 GB, the tables here 2.5 GB. The reason is the way in which these files write a polynomial. A polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^W + a_2 2^(2 W) + ..        W = 32 to 80

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Many of the binary digits of a place are not used, and in decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to such tables. It is here so that the tables can be understood; a reader does not need it.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of about 70 texts. Seven files of `NPFR` with definitions and lemmas stand in the tables too; they are part of the library.

## What a file says

The pieces lie far out in one variable:

* `..R<k>`: up to 30 records of one piece. A record is a tube around one solution over a box of three parameters. Theorem `ok<i>`: the kernel computes the tube test, the tube has the shape and the equations of its kind, and a killing quantity and a phase quantity are positive on it.
* `..UD`: the tube of one further quantity `U` over the parameter box of the piece, and its test (`U_ok`).
* `..Piece`: the records put together. `okAll` collects the facts of all records, `pairsOK` is one more test over pairs of records, and theorem `piece` is the statement of the piece over a box of w, q, t.
* `NPFR.RR..`: one leaf of the corner cover is led to a piece: the point of the leaf lies in the family that the piece treats.

## Where the numbers come from

Searches in floating point: Newton's method for a solution in the middle of a box, a fit of polynomials over the box, an approximate inverse of the linear part, radii with which the exact integer test passes, and halvings until every box has a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about a second, because its whole block is read.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file.

## What does not repeat to the byte

Nothing. All texts were read back out of the tables, by the reader of this program and by a second one that shares no code with it, and compared with the list of the Lean sources: 22,126 of 22,126 have the listed SHA-256 (the seven library files are counted here).
