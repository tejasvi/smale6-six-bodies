# Four cells to a file, input 33

This folder writes 2,427 Lean files, the package `FGRA833`, byte for byte but for the stored comments of 16 files (see the end): `bash make.sh MODULE OUT`. They are used in input 33, below the theorem `D3ASM1.LastThmR23`. The other packages whose names begin with `FGR` have a folder of their own.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts take 1.8 GB, packed some 790 MB, the tables here 451 MB. A polynomial with integer coefficients a_0, a_1, .. stands in these texts as one integer a_0 + a_1 2^96 + a_2 2^192 + .. in decimal, because the kernel multiplies such integers fast. Of the 96 binary digits kept for a coefficient often only a part is used. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`. Nothing is read outside this folder (`INPUTS.tsv`: none).
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of texts.

## What a file says

* `FGRA833.Z1DB.<name>`, `FGRA833.Z4D.<name>`, `FGRA833.U12D.<name>` hold one to four cells each. A cell is a small box of the three parameters of one chart together with one certified solution of the equations over the whole box: centres as polynomials of degree at most three (`cenSt`), an approximate inverse of the linear part (`ySt`), radii (`radN`, `rinN`), and the contraction test, computed by the kernel. A second test then shows that the cell is held (theorem `held`: `HeldW` in `Z1DB`, `HeldF` in `Z4D` and `U12D`): for every triple of masses of the cell there is a solution in the region, it is unique up to the sign of one root, and every solution in the region meets the criterion `TriHoldQ` of the library, also after the exchange of two bodies. A cell of `Z1DB` may reach `w = 0`; there the statement is for the masses with `w > 0`.
* The other 21 files hold the charts, their links and the joins of these cells.

## Where the numbers come from

They were searched, not derived: Newton's method in floating point for the solution at points of the box, a fit of polynomials, an approximate inverse, and radii with which the exact integer test passes; a box that fails is cut. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. No file reads or starts anything while it compiles.

## What does not repeat to the byte

Nothing known. All 2,427 texts were written by this program and compared with the published list of SHA-256 sums: 2,411 are the same. The other 16 differ in their stored comments only: the name of a note, its hour or the number of a plan is left out. The number of lines is the same, and nothing outside a comment is changed. `names/heads_changed.tsv` names them, each with the SHA-256 of the text as this folder writes it.

The heads of the files name the programs that wrote them first and their makers. These short names have no other meaning; they stay because Lean keeps such a head inside the compiled file.
