# One zero over large boxes beside equal masses

A program that writes the 6,681 Lean files `Q49L.*`: `bash make.sh MODULE OUT`. 6,528 of them come out byte for byte as they were compiled; in the other 153 one comment has other words (see below).

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 1.7 GB, the tables here 0.8 GB. The reason is the way in which these files write a polynomial. A polynomial with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^96 + a_2 2^192 + ..

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Most coefficients are small or 0. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` (one page) takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts.

The folder reads nothing from outside.

## What a file says

The files belong to input 33 (`D3ASM1.LastThmR23`). Each treats one solution (`Z` or `KZ` and its number) of the ten equations `Z10`, for masses beside equal masses, in two charts `L1` and `L2`.

* `Q49L.Z<number>L1r..`, `..L2r..`, `..allxb..` and the same with `KZ` (4,318 files): the certificates of some large boxes. The kernel computes the row test of all of them (`chk`), and `ok` collects the facts that a tree needs.
* `..allT`, `..eallT` (126): the tree over all boxes of one solution in one chart. `piece`: over every mass of the union of the boxes exactly one zero of `Z10` lies in the set of the tubes. It says nothing of zeros outside of the tubes.
* `Q49L.KZT..`, `Q49L.ZT..` (55): one large box and the checked tree of its eight halves.
* `..LayerJ`, `..LayerH` (117): the pieces of both charts joined to one, and this piece over a box of masses.
* `..hMa<n>`, `..hNb<n>`, `..eKa<n>` and the like (1,398): `killedOn`, for some leaves of such a tree: every zero in the tube of the leaf over the masses of a region has the stated property.
* `..hKill`, `..eKill` and the like (65): from these leaves, for a whole box of masses with some further inequalities: a zero of the tube set lies in a set with the six kills.
* `..hDisc.`, `..eDisc.` (56): a small disc at one exact mass lies in the tube set of the joined piece; there the piece meets the tubes of other files.
* `Q49L.WG.`, `WE.`, `WF.`, `WN.`, `KZQ.` (541): one cell of the package `C147E`: every zero in its tube has the stated property (`killedS`), by a tree of halvings with one computation of the kernel at every leaf.
* `ChL1Body`, `ChL2Body`, `EHoldW..`, `T1IdV1`, `T1PhiLV1` (5): the equations of the two charts, and lemmas for the tests.

The files import each other and modules of the library; the cells of the last but one kind also import files of the package `C147E`, which stand in another folder.

## Where the numbers come from

A search in floating point: the solution in the middle of a box, polynomials that follow it over the box, and radii with which the exact integer test passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes a quarter of a second, all of them half a minute on eight processors.

## What does not repeat to the byte

153 files have a neutral head: one stored comment has other words than ours, and because such comments are kept in the compiled file, their compiled files differ from ours in this comment and in nothing else: 103 trees (`..allT`, `..eallT`: the line above the node checks named a page of notes), 33 files `..Kill..` and 16 files `..Disc..` (a word about who worked on a part, or an hour), and `Q49L.T1IdV1`. The number of lines is the same. `changed-comments.txt` names them.

## How the tables were checked

All 6,681 texts were put together out of the tables by a second reader, written in another language without any code of this program, and compared with their SHA-256: all right. `make.sh all` wrote all 6,681 texts as well: all right. A table with one changed byte was refused.
