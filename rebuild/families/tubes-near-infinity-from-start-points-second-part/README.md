# Tubes near infinity, computed again from start points, second part

This folder writes 165,986 Lean files (4.0 GB of text): all of `C143ESC`, `C143ESCH` and `C143NRH1`. They belong to input 20. The folder itself has 136 MB: the long numbers in these files, 243,653 packed tubes, are computed again from start points. The C++ program is the one of `tubes-near-infinity-from-start-points`; this folder does not read that one.

| names | files | text | content |
|---|---|---|---|
| `C143ESC` | 130,336 | 2.2 GB | slabs of the two masses: lists of tubes, for each tube one test with the tree of its neighbours, and the joins for a whole slab; also the general theorems of these tests |
| `C143ESCH` | 17,144 | 1.1 GB | narrow slabs: tubes in a chart and in its inverse, the test that they follow each other without a gap, and the common edges of neighbouring slabs |
| `C143NRH1` | 18,506 | 0.7 GB | narrow strips of the two masses: tubes in two charts, their tests, four facts on each tube, and some boxes |

`names/` has the exact lists.

## What a tube is

In a chart near infinity six unknowns solve six polynomial equations that depend on one mass and on one complex variable. A piece belongs to a short interval of the mass and a disc of the variable. It holds six polynomials in both that follow one solution, a radius around each, 36 polynomials for an approximate inverse of the matrix of derivatives, and 42 exact bounds. All these are whole numbers at 2^-60, packed into ONE natural number with some 13,400 hexadecimal digits in the mean. The Lean kernel unpacks it (`decode`) and tests in whole numbers that there is exactly one solution in the tube at every point (`finOK`, `rowOK`, `colOK`). Where a number came from does not enter the proof.

## How to call it

```
bash make.sh C143ESC.Prod.S029.L2 OUT         # one file, .3 to some 10 seconds
bash make.sh all OUT                          # all files, one processor hour, shared by all processors
bash make_many.sh NAMES OUT                   # all files whose names stand in the file NAMES, in one go
```

It needs Python 3 (3.8 or later) without further packages, and for the 867 files with packed tubes a C++ compiler (`g++` or `clang++`, or `CXX=..`). The first call compiles `program/pieces.cpp` and keeps the result in the folder for temporary files (`TMPDIR`). No other folder is read.

## What the program does

`program/fill.py` writes the 92,332 files without long numbers from templates and tables (`data/short/`).

`program/write.py` writes the other files. `data/lists/` holds their text without the long numbers and says which number comes in which place: a packed tree or the like, stored there (200,515 numbers), or a tube. Some tubes stand in several files; there are 275,012 places for the 243,653 tubes.

`program/pieces.cpp` computes the tubes, block by block (128 a block, `data/pieces/`; how a tube stands in this table is said in `program/table.h`):

1. The start. For 92,296 tubes it is a cell of a grid: from one solution (`data/starts.txt`) the program follows the solution over the points (i + k I) / 32 of the disc of radius 3/4, and into smaller cells where they were needed. The numbers of these tubes come out with no difference at all. For the others twelve short numbers in the table give the start.
2. Newton's method gives the solution at the centre and at 16 x 16 points around it, and the inverse of the matrix of derivatives there; a Fourier transform turns both into polynomials.
3. The table gives the small differences between these numbers and the ones that were found first, in units of the last place. They come from the way on which the first program had reached the centre.
4. The bounds are computed exactly in whole numbers (`program/exact.h`), and all of it is packed into one number.

For 274 tubes no start led close enough; they stand as numbers in `data/pieces/stored.xz`.

The program compares every text with `data/sums.tsv.xz` before it lays it down; a text with another sum is not written, its name is printed, and the call ends with code 3.

## What the digits depend on

The numbers were first made in Python with numpy, on processors of more than one kind. `program/floats.h` and `program/linear6.h` take the same steps one by one, with +, -, *, /, square root and the fused product-sum only, so that every processor and every C library gives the same digits; which of the orders was used stands in the table for each tube. The order of the steps is that of OpenBLAS (linear systems), NumPy (powers of complex numbers) and pocketfft (Fourier transform); their notices stand at the head of these two files.

## Same bytes, and a neutral head

All 165,986 texts were written in two whole runs, and the written files have the sums of the table: once in a plain Debian 13 without network (Python 3.13, the C++ program built there by g++ 14.2, the names in random order, `make_many.sh`), once with Python 3.14 and a build made on another system (C library 2.43). 480 tubes, drawn by lot, were also computed by a build without fused instructions and by one without optimisation: the same digits.

Of the 165,986 texts 165,813 have the published SHA-256. In the other 173 (140 of `C143NRH1`, 19 of `C143ESCH`, 14 of `C143ESC`) a comment had named the program and the place of the file from which the text was made; these words are left out here, with the same number of lines. With the old words in place each of them has the published sum, too. `data/sums.tsv.xz` gives the published sum of every module and, for these 173, the sum of the text as it is written here. In 148 of them it is a comment that Lean keeps (`/-! .. -/`), so the compiled file differs from ours in it and in nothing else; in the other 25 it is a plain comment, which Lean does not keep.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1; the options that a file needs stand in the file. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.
