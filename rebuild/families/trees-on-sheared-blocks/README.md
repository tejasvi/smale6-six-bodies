# Trees on sheared blocks

    bash make.sh W1Fc2025_P0M000_v1 OUT      writes OUT/W1Fc2025_P0M000_v1.lean
    bash make.sh ALL OUT                     writes all 191,276 files

`program/print_cell.py` writes the Lean files `W1Fc<cell>_P0*` from the 80 tables in `data/`, one table a cell. `make.sh` calls it and reads nothing outside this folder. `MAP.tsv` counts the kinds of files. The theorem that uses all of them is `H2bP2FinalV1`.

## What such a file says

A file `M..` states `ModOkSF` for one part of the tree of its cell, for instance `ModOkSF BLK MBOX2174 MSK2174 MB2174 TR2174`. In plain words: a box in six real coordinates is halved again and again until, on every piece, one of three tests in whole numbers answers yes; the statement says that the pieces are those of the tree and that every test answers yes. The file `Main` of a cell concludes `PSSNoFace`: every solution of the equations in the closed block of the cell satisfies the conditions on its five squares and on its ring strictly, so none lies on these faces. The block is sheared: the coordinate x2 runs in a band that moves with t = x3 - x2, so the two together fill a parallelogram, not a rectangle.

## The tables

Plain text, packed with zstd (`--long=27`). The head of `program/print_cell.py` names every line. A table holds the rational numbers of the block and a tree: the order in which a box of six coordinates was halved, and one letter for every leaf. The tree is cut into parts of at most 1200 leaves, one line and one Lean file for each.

## Where the trees come from

They were searched by a program that halves a box until a test in integer arithmetic holds on every leaf. Nothing about the search enters the proof. The program here is the writer with which the files of the proof were made, taken out of its working folder; all 191,276 files come out byte for byte.

## Head comments

The comments `/-! .. -/` at the head of the files `Blk`, `All` and `Main` name their makers and the programs that first wrote them. They are stored in the compiled file, so they stay as they are.

## Versions, time, options

Python 3 (tried with 3.13, standard library only) and zstd. One file takes a fraction of a second, a whole cell a second to some minutes. Lean 4.35.0, Mathlib at commit 56a005855ea1, `-j1`; whether every file was compiled with `-DElab.async=false` is not known: the question mark in `MAP.tsv`. The files `All` need much memory in Lean: 18 GB were measured for a cell of 10,309 parts, larger cells need more. Lean reads nothing but the imported files while it compiles these.

## What does not repeat to the byte

Nothing.
