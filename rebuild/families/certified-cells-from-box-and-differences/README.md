# Certified cells from box and stored differences, input 33

This folder writes 58,737 Lean files: modules `T9PH2.CB.<chart>C.<zero>P<number>` and `T9PH2.C01C2C.<zero>P<number>` with up to 16 certified cells each, and the data files of single cells (`T9PH2.CB.<chart>.<name>`), 804,068 cells in all. They are used in input 33, below the theorem `D3ASM1.LastThmR23`. For these cells the start values of the search were lost, so their numbers cannot be computed again to the last digit from a few values; the cells whose start values are there have a folder of their own, `certified-cells-from-start-states`, and its page explains what the files say: over a box of three parameters exactly one solution of the chart equations lies in a tube around a centre, and over the masses of the box the tube is a finite piece (`PieceF`). A data file of a single cell holds only the numbers; its tests and theorems are written by the folder `single-cells-tests-and-statements`. Five small files are no cells; they join pieces (the last line of `MAP.tsv` names them).

## How to call it

```
bash make.sh T9PH2.CB.CR0KC.fcr0kB4O0930P0 OUT     # one file, some seconds
bash make.sh all OUT                               # all files; as many processes as the machine has processors, about 0.5 seconds of one processor a file
python3 program/make_cells.py check                # makes all texts and compares their SHA-256 with data/new_sums.tsv.xz
```

It needs Python 3 without further packages and a C++ compiler `c++`. The large files `data/cells-00.xz` to `data/cells-06.xz` (12.2 GB together, one line each in `DATA.tsv`) have to lie in `data/`.

## What the program does

`program/cells.cpp` reads the box and a rough zero of a cell and computes the zero and the inverse matrix at the Chebyshev nodes more exactly than double precision needs, makes the same fits as the search, all in a fixed order of plain operations that gives the same digits on every machine, and adds the stored differences to the saved numbers (10 to 16 bits a number, the rounding noise of the search). The rest of the text stands in `data/` as it is, with `@` in place of a long number; the head of `program/make_cells.py` explains the format. 376 files whose numbers cannot be computed in this way stand there whole.

## Where the numbers come from

From a search over trees of boxes: a box for which the test of the contraction failed was halved, and the solution was followed from the centre of the box to the centres of its halves. Nothing about the search enters the proof: Lean checks every test again. The search programs are not part of this folder.

## Same bytes, and a neutral head line

All 58,737 texts were written with this program from this data. In 54,334 of them one plain comment line named the program that wrote the file first; this line is neutral here, with the same number of lines. With the old words in place every text has the published SHA-256 of the Lean text. `data/new_sums.tsv.xz` gives for every module the published sum and the sum of the text as it is written here. Lean does not keep plain comments, so the compiled files are the same. The heads of the files, which Lean keeps, name the programs that wrote them first and their makers; these short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. In the map a question mark stands behind the option for the packages `T9PH2.CB.T13..`: part of them was compiled with two threads and without this option. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
