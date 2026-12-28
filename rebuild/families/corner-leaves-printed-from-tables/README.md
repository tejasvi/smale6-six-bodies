# Leaves near a corner in two charts, printed from tables

A program that writes 27,104 Lean files (`LHBB1`): `bash make.sh MODULE OUT`. They stand below the theorem `D3ASM1.LastThmR23`. Two more files of the family hold definitions and general lemmas; they are in the library.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts take 9.1 GB, packed some 3.1 GB, the tables here 1.46 GB. Nearly all of the texts are rows of whole numbers packed into single integers of 97,536 binary digits, 762 places of 128 digits, every place moved up by 2^127. Most places need only 20 to 80 digits, but in the long number no place looks empty, so no packing program sees it. `program/packed.py` takes such an integer apart and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them. It needs Python 3.8 or newer without any further package, and `zstd`.
* `program/packed.py`: integers and their places. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. `program/make_data.py`: the way from the texts to the tables, run once.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. In a billion bytes of numbers some look like a word or an address by chance; in the 12 blocks where that happened the numbers are combined with a fixed byte (`mask`, see `book.py`).

## What a file says

Near a corner of the region the equations are written in two charts, `A` and `B`. The part of the region that belongs to a chart is cut into boxes in three real parameters. `LHBB1.LHBLeaf.<number>` holds the certificates of sixteen boxes: approximate solutions as polynomials of degree two in the parameters, an approximate inverse of the linear part, radii, all as whole numbers; long rows of them are packed into single numbers. `LHBB1.L3SALChk.<number>` and `LHBB1.L3SBLChk.<number>` hold further tests of the same boxes. All tests are evaluated by the kernel (`decide +kernel`).

## Where the numbers come from

They were searched, not derived. The head of each file names the record file from which it was written.

## Neutral heads

The stored head of the files `LHBB1.LHBLeaf.*` ended with the folder of the record file; here it names only the file. A head comment is stored in the compiled file, so these 13,552 files differ from ours in this comment and in nothing else.

## Versions and time

Nothing outside this folder is read (`INPUTS.tsv`: none). Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled one file at a time with `--threads=1 -DElab.async=false --tstack=1048576`. One text is written in about a tenth of a second.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## How the tables were checked

A second reader of the tables, written in another language without any code of this program, put all 27,104 texts together and compared each with the list of SHA-256 sums (for the files with a changed head, with the sum of the text with the new line): all right.
