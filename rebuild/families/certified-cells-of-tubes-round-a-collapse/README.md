# Certified cells of tubes round a collapse, with their long numbers written small

All 736 modules `R0CT..` of input 3 come out of this folder byte for byte: 370 MB of texts, some 160 MB packed, out of 34 MB of tables. The modules `R0CS..` import them, and `RCSA1.Slice.FillLV16` of input 3 uses these.

## What the files say

Each file is one part of a tube round a collapse of three bodies, a box of three parameters with one zero of the equations of a chart: polynomials `cenSt` for the zero over the box, polynomials `ySt` for an approximate inverse of the
derivative there, and radii, all as whole numbers. The kernel evaluates the equations over the box and compares the row sums with the radii (`decide +kernel`). From this test follows that at every point of the box exactly one zero lies
in the tube round `cenSt` (theorem `tube`), and in smaller radii (theorem `loc`). 188 of the cells have 9 unknowns, 548 have 25: the six of the configuration and further ones for quantities that the tests need.
Then tests on the same numbers (`chkG`, `okZ`, `okA`, `okK`) lead to the theorems `..leaf` (`RLF1.LeafCloseDXrG (10 ^ 4)`): no end of a curve of solutions has its block over this part of the tube, in the sign class of
the tube, with `19 m0 <= m4` and `m0 + m4 >= 10000 (m1 + m2 + m3 + m5)`, apart from the kinds that other files treat.

## What the program does

```
bash make.sh MODULE OUT          # one text, to OUT/<its path>.lean
bash make.sh all OUT 8           # all of them, with 8 processes
bash make.sh all - 8             # writes nothing: all texts are made and compared with data/SUMS.tsv.zst
```

Nearly all bytes of these texts are the coefficients of `cenSt` and `ySt`. They were found once by a least-squares fit at Chebyshev nodes in double precision. `program/cells.cpp` does this fit again from the box of the cell, a rough zero
and the equations of the chart, more exactly than double precision needs, and adds the stored differences to the saved numbers, some 14 binary digits each. All its operations stand in a fixed order and are plain double operations or sums of
two doubles made of them, so every processor gives the same whole numbers. The rest of a text is kept as it is. (The same program as in the folder `certified-cells-of-twenty-three-families`.)

* `data/texts_00.tar.zst`: the texts with `@`, `#` or `~` in place of a long number, one `@` for a whole list in its usual form.
* `data/cells_00.zst`: the rough zeros and the differences, in pieces that can be opened one by one, as bytes of seven binary digits.
* `data/where.tsv.zst`: for each module the place of its cell. `data/charts.txt`: the equations of the six charts; the head of `program/cells.cpp` explains the form. `data/SUMS.tsv.zst`: module and SHA-256 of its text.

`cells enc` is the way back, from texts to differences; with it the tables can be made again from the texts.

## What was compared

All 736 texts were written with this program and these tables to files, and each has the SHA-256 of the list of Lean sources (Debian 13 with g++ 14.2 and Python 3.13.5; once more with the program compiled for the plain x86-64 instructions,
without a fused multiply-add: the same bytes).

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one), Python 3.8 or later without further packages, `zstd` and `tar`. The options matter: `-ffp-contract=off`, and never `-ffast-math`; `make.sh` sets them. The first call compiles the program,
some ten seconds; after that a text takes about a second.

The program reads nothing outside of this folder.

## Compiling the Lean texts

Lean 4.35.0 with the Mathlib of this release; options of the command line `--threads=1 -DElab.async=false`. Nothing outside the text is read while such a file compiles, and nothing is started. The heads of the files name the programs that wrote
them first and their makers by short names, which have no other meaning; they are the same as in the list, byte for byte.
