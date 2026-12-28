# Boxes at the end of a pair of solutions

A program with its tables. It writes 47,613 Lean files `MmPair.EndCell_*` below input 24to27 byte for byte: `bash make.sh MODULE OUT`.

`bash make_many.sh NAMES OUT 8` writes the texts of all modules that stand in the file NAMES, one a line, with 8 processes.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends. The 18 other modules of `MmPair` are definitions and lemmas; they stand in the common library.

## Why a program and not the texts

Packed, the texts take some 7.4 GB, the tables here 5.4 GB. The reason is the way in which these files write a polynomial. A polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^W + a_2 2^(2 W) + ..

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Of the W binary digits kept for a coefficient only a part is used. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## What a file says

A file holds one small box of the parameters and a list of classes of solutions near it, ten to twelve in the 343 files looked at. For every class it gives a tube and the discs of its values as long integers. The kernel computes the tests on these integers, one theorem for a class (`y<i>_ok`, in some files also `x<i>_ok`), and the last theorem `E_ok` puts them together: all facts of this block hold. The covers `MBX` and the leaves `MMB` read `E_ok` and nothing else of the file.

The name carries the box and the solution (`m05p02_0`), before it one or two letters for the run, after it the part of the box.

## The files of this folder

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts; the five large ones are named in `DATA.tsv`, `samples.book.zst` holds the blocks of the two samples.

The folder reads nothing from outside.

## Where the numbers come from

They were searched in floating point and rounded to integers: programs followed the solutions, fitted polynomials and halved the box until every part had a reason. The proof uses only the integers that stand in the file and the tests that Lean computes on them. The search itself is not part of this folder. Other numbers that pass the same tests would do as well.

## Versions and time

Lean 4.35.0. Written and tested with Python 3.13 and zstd 1.5. One text takes a second or less, all of them less than an hour of one processor (reading the tables; writing the files to a disk comes on top).

## What does not repeat to the byte

328 files have a neutral head: they differ from ours in one line of a plain comment, from which the short name of the maker was taken out. A plain comment is not stored in a compiled file. `CHANGED.tsv` names them, with the sum of our text and the sum of the text written here. All other texts are the same byte for byte. Every file has a stored comment with its box, the number of its classes and the short name of the program that wrote it; it stays.

## How the tables were checked

A second reader of the tables, written in another language without any code of this program, put all 47,613 texts together and compared each with the list of SHA-256 sums: all right. The program of this folder did the same: all right.

## Compiling

Nothing outside the text is read while such a file compiles, and nothing is started.
