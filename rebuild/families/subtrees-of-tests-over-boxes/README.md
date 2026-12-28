# Subtrees of tests over boxes

A program that writes 28,520 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the files of the package `Y2R0C` of input 3; they stand below `RCSA1.Slice.FillLV16`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 2.6 GB, the tables here 1.1 GB. The reason is the way in which these files write their numbers: many numbers stand in the Lean text as one long integer in decimal, each with a fixed number of binary digits of its own, because the kernel cuts such an integer into its parts fast. Of the binary digits kept for a number only a part is used, and many numbers end in zeros because they were floating point numbers times a power of two. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart into its numbers and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. The books are large and lie in the record of the tables; `DATA.tsv` has their sizes and sums. Put them into `data/` before `make.sh` is called.
* It needs nothing from other folders (`INPUTS.tsv`: none).

## What a file says

A tube over a box is closed by a tree: the box is halved until one test passes at every leaf. A file holds one part of such a tree (the subtree at the node that its name says) with the numbers of its leaves; the kernel computes the test of the whole subtree and it answers yes. Other files of the package hold the data of a tube or put the parts of a tree together.

## Where the numbers come from

The writers are programs in whole numbers; they read the records of the tubes and exact rows, which were found by searches in floating point. The proof uses only the integers that stand in the files and the tests that Lean computes on them.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about a third of a second, all of them some three hours on one processor.

## What does not repeat to the byte

Neutral head in 514 files: their stored head comment named, beside the program that wrote them, a line of our work with an hour; these words are left out, no line more or less and nothing else changed. `data/new_sums.tsv` has for them the sum of the list and the sum of the text as it is written here; their compiled files differ from ours in this comment and in nothing else. All other texts are the same byte for byte as those from which our compiled files were made. The first comment of a file names the program that wrote it and its maker; these short names have no other meaning, and since the comment is stored in the compiled file it is left as it is.

## How the tables were checked

Every one of the 28,520 texts was written once by the program of this folder as it lies here (`make.sh`), and its SHA-256 is the one in the list of the Lean sources; for 514 of them, whose head has a neutral word, it is the one in `data/new_sums.tsv`. Before that a second reader of the tables, written in another language without any code of this program, had put all texts together, with the same result.
