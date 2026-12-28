# Certified cells of the other families, with their long numbers written small

This folder writes 230,066 Lean files with 406,452 cells, byte for byte: 68 GB of texts out of 5.2 GB of tables. They belong to 330 packages that were made by many hands with the same kits; the import graph of the proof was asked for every file that uses one of these kits. `MAP.tsv` has a line for every family with 100 such files or more, and five lines for the small ones; each line has the list of its names in `names/`. Files of the same kind of other packages stand in `certified-cells-of-twenty-three-families`, `certified-cells-from-box-and-differences`, `cells-written-from-box-and-system` and other folders.

## What the files say

A cell is a box of three parameters (or a curved or slanted piece of the parameter space) with numbers for one zero of the equations of a chart, or for a pair of zeros written as centre and direction: polynomials `cenSt` for the zero over the box, polynomials `ySt` for an approximate inverse of the derivative there, and radii, all as whole numbers. The kernel evaluates the equations over the box and compares the row sums with the radii (`decide +kernel`). From this test follows that at every point of the box exactly one zero lies in the tube round `cenSt`. What a family makes of it is said in its line of `MAP.tsv`: the zero lies in smaller radii (`loc`), it meets an exclusion criterion of the library (`held`), a finite piece of zeros over the masses of the box (`piece`), or only the answer of the test, which other files use. In some families the numbers stand in one file as definitions and the tests in others.

Trees, joins and tests without long numbers belong to the same families, but not to this folder.

## What the program does

```
bash make.sh MODULE OUT          # one text, to OUT/<its path>.lean
bash make.sh all OUT 8           # all of them, with 8 processes
bash make.sh all - 8 L2T35T.     # writes nothing: all texts whose name begins with L2T35T. are made and compared with data/SUMS.tsv.zst
bash make_many.sh NAMES OUT 8     # the texts of all modules that stand in the file NAMES, one a line, with 8 processes
```

Nearly all bytes of these texts are the coefficients of `cenSt` and `ySt`. They were found once by a least-squares fit at Chebyshev nodes in double precision. `program/cells.cpp` does this fit again from the box of the cell, a rough zero and the equations of the chart, more exactly than double precision needs, and adds the stored differences to the saved numbers, some 14 binary digits each. All its operations stand in a fixed order and are plain double operations or sums of two doubles made of them, so every processor gives the same whole numbers. The rest of a text is kept as it is.

* `data/texts_NN.tar.zst`: the texts with a sign in place of every long number (the head of `program/cells.cpp` explains the signs).
* `data/cells_NN.zst`: the rough zeros and the differences, in pieces that can be opened one by one, as bytes of seven binary digits. The large files are named in `DATA.tsv` and have to lie in `data/`; the last, small one holds the cells of the samples.
* `data/where.tsv.zst`: for each module its pack of texts and the place of its cells. `data/charts.txt.zst`: the equations of the charts. `data/SUMS.tsv.zst`: module and SHA-256 of its text.

`cells enc` is the way back, from texts to differences; with it the tables can be made again from the texts.

## What was compared

All 230,066 texts were written with this program and these tables and compared by their SHA-256. 229,887 are the texts of the list of Lean sources. In 179 files some words of a comment were taken out before (names of folders and programs), nothing else: `CHANGED.tsv` has the sum of the list, the sum of the text as it is written here, and which comment it was. In 91 of them it is a comment that Lean forgets, in 88 the comment at the head of the file, which the compiled file keeps; definitions, statements and proofs are the same. 17,304 texts of eight packages were made once more with a program compiled for the plain x86-64 instructions, without a fused multiply-add: the same bytes.

Where the names in a text do not say which system of equations its cells belong to, the packed cell holds a check number of the system.

## Where the numbers come from

Searches in floating point: Newton's method in the middle of a box, fits of the zero and of the inverse over the box, radii with which the exact integer test passes; where it failed, the box was halved. The proof uses the integers and the tests, not the search.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one), Python 3.8 or later without further packages, `zstd` and `tar`. The options matter: `-ffp-contract=off`, and never `-ffast-math`; `make.sh` sets them. Tested with g++ 15.2, Python 3.13 and zstd 1.5. The first call compiles the program, some ten seconds; after that a text takes about a second.

The program reads nothing outside of this folder.

## Compiling the Lean texts

Lean 4.35.0. Nothing outside the text is read while such a file compiles, and nothing is started. The heads of the files name the programs that wrote them first and their makers by short names, which have no other meaning.

## What does not repeat to the byte

Nothing but the 179 comments named above.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 230,066 files 229,589 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
