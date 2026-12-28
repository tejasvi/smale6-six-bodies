# Six families of files with long integers

A program with its tables. It writes 88,261 Lean files byte for byte: `bash make.sh MODULE OUT`.

`bash make_many.sh NAMES OUT 8` writes the texts of all modules that stand in the file NAMES, one a line, with 8 processes.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

| family | files | what a file is |
|---|---|---|
| `SLTW` | 52,068 | boxes of one piece beside a curve, with the test `gridTw` for each |
| `SLTD` | 5,429 | the records of tubes that the files `SLTW` read: definitions, no theorem |
| `KTR0M` | 8,667 | one tube, or a part of one: lists of polynomial steps, trees of boxes, tests of a tube that was cut |
| `MU2C` | 11,885 | certificates of single roots and of pairs (`K`), their kills (`KK`), the parts and the whole of one region |
| `PC2BL` | 5,287 | tubes of pairs of solutions in a large chart (`S`), and their pieces in one statement (`C`) |
| `S0L1T` | 4,925 | the trees that put tubes of middle size together over their start boxes. The 1,457 files with the certificates of these tubes (`S0L1T.D..C..`) are not in this folder |

`MAP.tsv` says for each kind of name what the kernel computes there and which theorem holds the answer.

## Why a program and not the texts

Packed, the texts take some 9 GB, the tables here 4.1 GB. The reason is the way in which these files write a polynomial. A polynomial with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^W + a_2 2^(2 W) + ..

in decimal (W = 96 in most of these files), because the kernel multiplies such integers fast, all coefficients at once. Of the W binary digits kept for a coefficient only a part is used. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files of this folder

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/<family>.book.zst`: blocks of up to 64 texts; the six large books are named in `DATA.tsv`, `samples.book.zst` holds the blocks of the samples.

The folder reads nothing from outside.

## Where the numbers come from

Searches in floating point: Newton's method for a solution in the middle of a box, polynomial models over the box, approximate inverses, radii with which the exact integer test passes, and halvings until every leaf has a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0. Written and tested with Python 3.13 and zstd 1.5. One text takes a second or less (some seconds for the largest, 3 MB), all of them less than an hour of one processor.

## What does not repeat to the byte

Nothing: all texts are the same byte for byte, the comments at their heads too. These name the program that wrote the file and its maker by short names, which have no other meaning.

## How the tables were checked

A second reader of the tables, written in another language without any code of this program, put all 88,261 texts together and compared each with the list of SHA-256 sums: all right. The program of this folder did the same: all right.

## Compiling

Nothing outside the text is read while such a file compiles, and nothing is started.
