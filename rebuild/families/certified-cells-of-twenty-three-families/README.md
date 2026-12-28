# Certified cells of twenty-three families, with their long numbers written small

This folder writes 56,036 Lean files with 116,692 cells, byte for byte: 20.3 GB of texts out of 1.2 GB of tables. The files stand below the closing theorems of the inputs 3, 33 and 35. `MAP.tsv` has one line for each family: the list of its names, who uses them, and what such a file says.

## What the files say

A cell is a box of three parameters (or a curved or slanted strip of them) with numbers for one zero of the equations of a chart, or for a pair of zeros: polynomials `cenSt` for the zero over the box, polynomials `ySt` for an approximate inverse of the derivative there, and radii, all as whole numbers. The kernel evaluates the equations over the box and compares the row sums with the radii (`decide +kernel`). From this test follows that at every point of the box exactly one zero lies in the tube round `cenSt`.

| families | files | cells | unknowns | what is added to this |
|---|---|---|---|---|
| `ULHN1`, `FMXE`, `CGTI`, `CB2T`, `SLNG`, `SLNM`, `C2FKX` | 12,833 | 36,040 | 6 to 20 | the zero lies in smaller radii (theorem `loc`) |
| `LBMIXW`, `E1H3W` | 7,875 | 31,114 | 9 | the same in one record a box (theorems `leaf<number>`) |
| `B40SN`, `B40SWP`, `B40SWWN`, `TMHKIC`, `E3CW` | 5,192 | 15,674 | 11 | every zero in the cell meets an exclusion criterion of the library (theorem `held`) |
| `AB2D`, `C13P35B` | 8,981 | 8,981 | 14 or 10, a pair of zeros | a piece of a cover over a rectangle of two masses (theorem `pieceFacts`) |
| `C13P35H`, `C13P35T` | 12,534 | 12,534 | 7, or 14 for a pair | the zeros over a strip of masses meet a criterion with a complex factor (theorems `kf`, or `kk` and `r0`) |
| `C147FDBLT`, `R0E3F`, `R0E3C`, `EPJZ` | 6,312 | 10,040 | 10, 18 or 24 | only the kernel test and its answer; other files use it |
| `C2LQ` | 2,309 | 2,309 | 20 | definitions and one general lemma on programs: the tests of the cell stand in other files |

A family has more files than the ones here: trees, joins and tests without long numbers are not in this folder.

## What the program does

```
bash make.sh MODULE OUT          # one text, to OUT/<its path>.lean
bash make.sh all OUT 8           # all of them, with 8 processes
bash make.sh all - 8 EPJZ.       # writes nothing: all texts whose name begins with EPJZ. are made and compared with data/SUMS.tsv.zst
bash make_many.sh NAMES OUT 8     # the texts of all modules that stand in the file NAMES, one a line, with 8 processes
```

Nearly all bytes of these texts are the coefficients of `cenSt` and `ySt`. They were found once by a least-squares fit at Chebyshev nodes in double precision. `program/cells.cpp` does this fit again from the box of the cell, a rough zero and the equations of the chart, more exactly than double precision needs, and adds the stored differences to the saved numbers, some 14 binary digits each. All its operations stand in a fixed order and are plain double operations or sums of two doubles made of them, so every processor gives the same whole numbers. The rest of a text is kept as it is.

* `data/texts_00.tar.zst` to `texts_04.tar.zst`: the texts with `@`, `#` or `~` in place of a long number (hexadecimal, decimal, decimal behind `nat_lit`), one `@` for a whole list in its usual form.
* `data/cells_00.zst` (1.2 GB, named in `DATA.tsv`; it has to lie in `data/`) and `cells_01.zst` (the three samples): the rough zeros and the differences, in pieces that can be opened one by one, as bytes of seven binary digits.
* `data/where.tsv.zst`: for each module its pack of texts and the place of its cells. `data/charts.txt`: the equations of the charts, 359 different ones under 3,421 names; the head of `program/cells.cpp` explains the form. `data/SUMS.tsv.zst`: module and SHA-256 of its text.

`cells enc` is the way back, from texts to differences; with it the tables can be made again from the texts.

## What was compared

All 56,036 texts were written with this program and these tables, and each has the SHA-256 of the list of Lean sources. 6,595 of them were made once more with a program compiled for the plain x86-64 instructions, without a fused multiply-add: the same bytes.

## Where the numbers come from

Searches in floating point: Newton's method in the middle of a box, fits of the zero and of the inverse over the box, radii with which the exact integer test passes; where it failed, the box was halved. The proof uses the integers and the tests, not the search.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one), Python 3.8 or later without further packages, `zstd` and `tar`. The options matter: `-ffp-contract=off`, and never `-ffast-math`; `make.sh` sets them. Tested with g++ 15.2, Python 3.13 and zstd 1.5. The first call compiles the program, some ten seconds; after that a text takes about a second, all of them less than two hours of one processor.

The program reads nothing outside of this folder.

## Compiling the Lean texts

Lean 4.35.0. Nothing outside the text is read while such a file compiles, and nothing is started. The heads of the files name the programs that wrote them first and their makers by short names, which have no other meaning.

## What does not repeat to the byte

Nothing: the texts are the same byte for byte, heads included.
