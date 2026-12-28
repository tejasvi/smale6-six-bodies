# Covers of tiles, each by one program and the constants of the tile

These are texts, not a program: 23,795 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorem of `HREST.ClosedAllV1`. 428 more files of the family hold definitions and general lemmas; they are in the library.

## What a file says

A program is a list of elementary operations on complex numbers (sum, product, inverse, root). Its inputs are some ten real variables of a box and several hundred constants; the constants belong to a tile. `PhiG` lists clauses of tests; the statement `QK` says: in every clause one test holds, a real or an imaginary part of a register is positive or negative.

* `<program>M<group>_c<number>` covers tiles of a group by boxes. For each box the kernel evaluates the program once in packed Taylor models of order two (`C133R2.treeCheckN`); a box may be cut into halves, then the tree of cuts stands in the file.
* `<program>M<group>_base` holds the constants, `<program>M<group>_S<number>` the relations between them.
* The files with a program's name alone hold the program and what is proved about it once for all tiles.

## Where the numbers come from

They were searched, not derived. A program halves the box of a tile until in every part one test of every clause can be shown, and writes down the cuts and the chosen tests. The constants of a tile are the bounds of the tile and the scales that keep the registers near one.

## Size

Not measured as texts. By the numbers in thirteen compiled files all texts together take well below 1 GB packed: the long numbers of a box differ from each other in few digits only.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## What does not repeat to the byte

Not tested for this folder. The files `..T0C<number>V1` store a warning with the place of the text (seen in one of them), so their compiled files have other sums elsewhere.
