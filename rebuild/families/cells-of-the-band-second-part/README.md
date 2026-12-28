# Cells of the band, second and third part, with their long numbers written small

1,138 Lean files of the package `P5BB`, input 33. Three more modules with this name belong to the library and are not here. The folder `cells-of-one-band-in-five-charts` has the first part of the same band.

## What the files say

The masses run over a band: three mass ratios with `r0 <= 29/3`, `r0 <= r1` and `512 r1 <= r2`. The zeros of ten equations are followed over this band, each zero in two charts of the variables. For every zero the box of the chart is cut into cells.

* `Z<zero><chart>Bc<number>`, `..Cc..`, `..Cac..` and so on (1,080 files) hold the cells, some 24 a file. A cell has a box of three parameters, a polynomial centre, an approximate inverse and radii, all as whole numbers; the kernel checks them (`decide +kernel`). The theorem `piece` of a cell says: over the masses of the box its tube has exactly one zero at every point. The theorem `k<number>`, which most cells have, says that the property `T1P` holds at every zero in the tube.
* `..BT`, `..CT`, `..CaT` and so on: the cells of one zero in one chart as a tree that fills the root box.
* `Z<zero>JC`, `..JS`, `..JW`, `..JX`: the zero over a part of the band as one piece, put together from its trees.

## What the program does

`bash make.sh MODULE OUT` writes the text of one module, `bash make.sh ALL OUT 8` writes all of them with 8 processes, `bash make.sh CHECK 8` makes all of them, writes nothing and compares every SHA-256 with `data/sums.tsv.xz`.

Nearly all bytes of a cell are the coefficients of its polynomials `cenSt` (the zero) and `ySt` (the inverse of the derivative). They were found once by a least-squares fit in double precision. `program/cells.cpp` does this fit again from the box of the cell and the equations of the chart (`data/chart.txt`), more exactly than double precision needs, and adds the stored differences to the saved numbers, some 12 binary digits each. All its operations stand in a fixed order and are plain double operations, so every processor gives the same whole numbers. The rest of a text is kept as it is. The head of `program/fill.py` describes the blocks in `data/`.

The program does not search new cells. It writes the saved ones.

## What was compared

All 1,138 texts were written again from `data/`; each has the SHA-256 of the list of Lean sources.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one) and Python 3.8 or later, no further packages. The options matter: `-ffp-contract=off`, and never `-ffast-math`. Compared with g++ 15.2 on x86-64 processors with AVX-512. One file takes some ten seconds, most of it for the compiler; for many files use `ALL`.

The program reads nothing outside of this folder (`INPUTS.tsv`: none).

## Compiling the Lean texts

Lean 4.35.0. Lean reads nothing but the imported files while it compiles them. The first comment of a text names the program that wrote it; these names mean nothing outside.
