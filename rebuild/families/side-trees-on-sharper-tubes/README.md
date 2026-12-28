# Side trees on sharper tubes

A program that writes 66,191 Lean files of the package `SLR0L` byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take 53 KB a file in one sample and 131 KB in another, the tables here 40 KB (2.6 GB in all). The reason is the way in which these files write a polynomial. A polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^W + a_2 2^(2 W) + ..        W = 96, 128 or 256

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Many of the binary digits of a place are not used, and in decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of about 70 texts; the files of one certificate stand in the same block.

## What a file says

A finished tube holds exactly one solution of the equations for all parameters of a box, and it has two sides (`A` and `B` in the head of a text). For every side a closing leaf is proved: a test on 28 quantities that are computed over the whole tube. The finished tubes are too wide for that, so each is first replaced by a sharper one inside it, and its box is cut into pieces.

* `..c<i>x`, `..X`: the sharper tube lies in the finished one (`cutP`), and the data of the pieces are its expansions about their centres, the rounding added to the radii (`str1` and `chkF`).
* `..c<i>p<j>`: one piece. Theorem `run`: the kernel runs the equations over the tube with exact integers; the outputs are 28 polynomials with error bounds. Theorem `tree`: a tree of halvings of the piece, and on every leaf one of the closing tests passes for these outputs.
* `..R`, `..p<j>r` and `..T`, `..p<j>t<k>`: the same two theorems in files of their own, the tree also in branches (`t`), where a piece is long.

The file above (package `SLR0H`) puts the pieces and the passage together to the closing leaf of one side of the finished tube.

## Where the numbers come from

The sharper tubes come from a search in floating point: Newton's method, a fit of polynomials, radii with which the exact integer test passes. The outputs of the exact run are computed with integers, and the trees were found by halving until every leaf had a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about half a second, because its whole block is read; all of them some two hours of one processor.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file.

## What does not repeat to the byte

Nothing. All 66,191 texts were read back out of the tables, by the reader of this program and by a second one that shares no code with it, and compared with the list of the Lean sources: 66,191 of 66,191 have the listed SHA-256.
