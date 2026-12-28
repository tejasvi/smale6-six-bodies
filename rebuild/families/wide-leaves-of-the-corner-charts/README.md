# Wide leaves of the corner charts

A program that writes 6,834 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the files of the packages `LBHCM1W` and `LBHB12W` of input 33.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 2 GB, the tables here 1.0 GB. The reason is the way in which these files write their numbers: many numbers stand in the Lean text as one long integer in decimal, each with a fixed number of binary digits of its own, because the kernel cuts such an integer into its parts fast. Of the binary digits kept for a number only a part is used, and many numbers end in zeros because they were floating point numbers times a power of two. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart into its numbers and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. The books are large and lie in the record of the tables; `DATA.tsv` has their sizes and sums. Put them into `data/` before `make.sh` is called.
* It needs nothing from other folders (`INPUTS.tsv`: none).

## What a file says

Near the corners of the mass space the solutions are followed in charts of their own. A leaf is a small box of three parameters with one solution over it; the leaves of these two packages have wide radii, so that few of them cover a region.

* `LBHCM1W.MPT.<place>P<i>`: a leaf with its numbers; statement `LeafK`: over every parameter point of the box there is one zero in it, located within small radii. `<place>E<i>`: enclosures of the quantities of the chart on this leaf (`EncB`). The other files of a place put its leaves together. Some files of this package are written by hand (`LBHCM1W.T2.MPa.T2MStrictV1` for instance: facts at a zero of the chart that follow from the tests of a leaf).
* `LBHB12W`: leaves of two charts with their numbers and tests; the leaf is a box in the sense of the union (`BoxOK`), which the package `LBHCA1` reads.

## Where the numbers come from

They were searched in floating point (a solution at the centre, an approximate inverse, radii), rounded to integers and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about a second, all of them some two hours on one processor.

## What does not repeat to the byte

Nothing: all texts are the same byte for byte as those from which our compiled files were made. The first comment of each file names the program that wrote it and its maker; these short names have no other meaning, and since the comment is stored in the compiled file it is left as it is.

## How the tables were checked

Every one of the 6,834 texts was written once by the program of this folder as it lies here (`make.sh`), and its SHA-256 is the one in the list of the Lean sources. Before that a second reader of the tables, written in another language without any code of this program, had put all texts together, with the same result.
