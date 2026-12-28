# Held cells of one chart, second part, with their long numbers written small

871 Lean files of the package `B40SFP`, input 33. The folder `held-cells-of-one-chart` has the package `B40SFW` in the same chart.

## What the files say

A file holds some ten cells of the chart `E3F`, a chart in which two zeros that come close together are followed as a pair. A cell is a box of three parameters. Its certificate has a polynomial centre, an approximate inverse and radii for eleven unknowns, all as whole numbers; the kernel checks them (`decide +kernel`). For each cell the theorem `held` says `HeldFWG`: the certificate is right on the cell; over each of its masses there is a zero in the region of the cell, and any two zeros there are equal or the two of one pair; and at every zero of the region the property `T1P` holds for the zero or for its image under `sw23`.

## What the program does

`bash make.sh MODULE OUT` writes the text of one module, `bash make.sh ALL OUT 8` writes all of them with 8 processes, `bash make.sh CHECK 8` makes all of them, writes nothing and compares every SHA-256 with `data/sums.tsv.xz`.

Nearly all bytes of a cell are the coefficients of its polynomials `cenSt` (the zero) and `ySt` (the inverse of the derivative). They were found once by a least-squares fit in double precision. `program/cells.cpp` does this fit again from the box of the cell and the equations of the chart (`data/chart.txt`), more exactly than double precision needs, and adds the stored differences to the saved numbers, some 12 binary digits each. All its operations stand in a fixed order and are plain double operations, so every processor gives the same whole numbers. The rest of a text is kept as it is. The head of `program/fill.py` describes the blocks in `data/`.

The program does not search new cells. It writes the saved ones.

## What was compared

All 871 texts were written again from `data/`; each has the SHA-256 of the list of Lean sources.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one) and Python 3.8 or later, no further packages. The options matter: `-ffp-contract=off`, and never `-ffast-math`. Compared with g++ 15.2 on x86-64 processors with AVX-512. One file takes some ten seconds, most of it for the compiler; for many files use `ALL`.

The program reads nothing outside of this folder (`INPUTS.tsv`: none).

## Compiling the Lean texts

Lean 4.35.0. Lean reads nothing but the imported files while it compiles them. The comments at the head of a text name the programs that wrote it; these names mean nothing outside.
