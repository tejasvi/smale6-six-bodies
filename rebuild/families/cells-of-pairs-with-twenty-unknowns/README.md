# Cells of pairs with twenty unknowns, with their long numbers written small

15,472 Lean files of the package `P1H3K35L`, input 33.

## What the files say

A cell has a box of three parameters and a certificate over it. The cells lie in 240 charts.

* 6,903 cells, in 220 charts, follow two zeros of ten equations together. The two zeros are `m + e d` and `m - e d`; one entry of `d` is set to 1. The twenty complex unknowns are `m`, the other nine entries of `d`, and `e^2`. The twenty equations are, for each of the ten, half the sum of its values at these two points and half their difference, divided by `e`.
* 473 cells, in 20 charts, follow one zero alone, with ten unknowns and ten equations. The names of these cells end in `A` or `B`.

The files:

* `L<chart>c<number>` and names like it (7,376 files): the numbers of one cell, all whole numbers: a polynomial centre, an approximate inverse, radii. The kernel computes the fast test of the certificate (`decide +kernel`) and it answers yes (`ok`).
* `H<chart>c<number>` (7,376): the same cell in the form that the files above read. The theorem `tube` says: over every point of the box there is exactly one zero of the equations of the chart in the tube (of the twenty equations: exactly one such pair). The theorem `loc` says that this zero lies in the inner box.
* `Ch<chart>` (240): the equations of a chart as a straight-line program. `Cse<chart>` (240): the same program with common parts taken out. `Cse<chart>_ok` (240): both compute the same rows.

## What the program does

`bash make.sh MODULE OUT` writes the text of one module, `bash make.sh ALL OUT 8` writes all of them with 8 processes, `bash make.sh CHECK 8` makes all of them, writes nothing and compares every SHA-256 with `data/sums.tsv.xz`.

Nearly all bytes are the coefficients of the polynomials `cenSt` (the zero) and `ySt` (the inverse of the derivative) in the files `L..`, 22,600 numbers for a cell with twenty unknowns, 7,300 for one with ten. They were found once by a least-squares fit in double precision. `program/cells.cpp` does this fit again from the box of the cell and the equations of the chart (`data/chart.txt`), more exactly than double precision needs, and adds the stored differences to the saved numbers, some 15 binary digits each. All its operations stand in a fixed order and are plain double operations, so every processor gives the same whole numbers. The rest of a text is kept as it is. The head of `program/fill.py` describes the blocks in `data/`.

The program does not search new cells. It writes the saved ones.

## What was compared

All 15,472 texts were written again from `data/`; each has the SHA-256 of the list of Lean sources.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one) and Python 3.8 or later, no further packages. The options matter: `-ffp-contract=off`, and never `-ffast-math`. Compared with g++ 15.2 on x86-64 processors with AVX-512. One file takes some ten seconds, most of it for the compiler; for many files use `ALL`.

The program reads nothing outside of this folder (`INPUTS.tsv`: none).

## Compiling the Lean texts

Lean 4.35.0. Lean reads nothing but the imported files while it compiles them. The comments at the head of a text name the programs that wrote it; these names mean nothing outside.
