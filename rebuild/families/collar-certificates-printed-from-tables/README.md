# Certificates near a collar, their gaps and unions, printed from tables

A program that writes 10,618 Lean files of the package `TCorner1`: `bash make.sh MODULE OUT`. They stand below the theorem `D3ASM1.LastThmR23`. Sixteen more files of the package hold definitions and general lemmas; they are in the library.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts take 2.75 GB, packed some .7 GB, the tables here .32 GB. A certificate stands in its file as one whole number: rows of numbers side by side, 128 binary digits for each, every place moved up by 2^127. Most places need far fewer digits, but in the long number no place looks empty, so no packing program sees it. `program/packed.py` takes such an integer apart and puts it together again. There are 39,461 of them.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh all OUT LANES` writes all of them. It needs Python 3.8 or newer without any further package, and `zstd`.
* `program/packed.py`: integers and their places. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. `program/make_data.py`: the way from the texts to the tables, run once.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. In so many bytes of numbers some look like a word or an address by chance; where that happens the numbers of a block are combined with a fixed byte (`mask`, see `book.py`).

## What a file says

The part of the region around the value 7/16 of the parameter t is written in two charts: `LBCol..` with t = 7/16 - nu^6 and `LBColM..` with t = 7/16 + nu^6. Each chart is covered by boxes in three real parameters.

* `..Leaf.<name>`: up to eight boxes. For each box a certificate `D<k>`: the centres of nine complex unknowns as polynomials in the parameters, an approximate inverse of the linear part, and the radii. The kernel evaluates its tests (`decide +kernel`): theorems `D<k>_kill`, `D<k>_killW`, `D<k>_h1`, `D<k>_sep2`, `D<k>_sep3`, `D<k>_ball`, `D<k>_root`, each of the form `C147LB.posTc .. = true`. What such a test means is a theorem of the library.
* `..Gap.<name>`: up to 100 theorems `C147LB.HBGL.GapOKQ .. = true`, 320,656 in all. Two certificates whose boxes meet are compared over a box that holds the common part: a bound for the gap between them, in the real and the imaginary part of each unknown, is at most the radius of the second certificate less a margin.
* `..Union.<name>`: the tables of the boxes of a chart, with the certificate of each box and its neighbours, the facts that the library's theorem on a union of tubes asks for, box by box, and the unions.

## Where the numbers come from

They were searched, not derived. The head of each leaf file names the record file from which it was written; heads name programs and makers by short names, which have no other meaning. Nothing in the texts was changed.

## Versions and time

Nothing outside this folder is read (`INPUTS.tsv`: none). Lean 4.35.0, Mathlib at commit 56a005855ea1. The files were compiled one thread at a time; whether further options were given was not collected for every file (`?` in `MAP.tsv`). One text is written in about a third of a second.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## How the tables were checked

A second reader of the tables, written in another language without any code of this program, put all 10,618 texts together and compared each with the list of SHA-256 sums: all right. Then 331 texts, drawn by lot with at least 20 of each line of `MAP.tsv`, were written one by one by `make.sh` in an empty place: all the same. In eight tries one binary digit of a table was changed: every time the program stopped without a text.
