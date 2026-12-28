# Cells beside a surface where two solutions meet

This folder writes 42,779 Lean files of the package `E1WC`, used in input 33 below the theorem `D3ASM1.LastThmR23`. The 24 other files of the package stand in the library.

## What the files say

A strip of the parameters (three real numbers) is cut into slabs. In each slab two solutions of the equations come together along a surface. In a chart with a square root in it the two become ordinary solutions, one on each side of the surface, and can be followed up to it.

| files | number | content |
|---|---|---|
| `E1WC.<run>B<n>` | 20,160 | certificates of one to four cells, 69,896 cells in all. Over a cell (a box in the three parameters) a chart with 10 or 12 complex unknowns has exactly one solution in a tube around polynomial centres (`tube`), this solution lies in a smaller inner box (`loc`), and `0 < |B|` and `9 |A| <= 8 |B|` hold for two quantities `A`, `B` of it (`hold`) |
| `E1WC.<run>H<n>`, `N<n>`, `R<n>` | 20,686 | the box of each cell and the statement that the files above need (`held`), without the certificate |
| `E1WC.QGz..` | 156 | the charts of the slabs, written by a program from the slab's surface |
| `E1WC.S<n>An..`, `Ap`, `Bn`, `Bp` | 1,714 | for one slab, one side and one of the two solutions a tree of cuts whose leaves are the cells; the end of a name is the path in the tree |
| `E1WC.S<n>R<n>`, `S<n>K<n>` | 44 | bounds of the surface on a slab, and the agreement of neighbouring slabs at their border |
| others | 19 | a chart and lemmas on which these stand |

A cell holds for every unknown a polynomial of degree 6 or 8 in the three parameters (`cenSt`), and a matrix of polynomials of degree 3 (`ySt`), an approximate inverse of the derivative. All numbers are whole, and the test is computed in Lean's kernel (`by decide +kernel`): a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh E1WC.E3SB6B00740 OUT                         # one file
python3 program/write_all.py data OUT 16 'E1WC\.QU.*'     # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                    # writes no text, only compares all 42,779 SHA-256 sums
```

It needs Python 3, the program `zstd` and, for the files with cells, a C++ compiler (`g++`, or `CXX=` another one). `program/cells.cpp` is compiled at the first need into a temporary folder; `CELLS=/path/of/the/compiled/program` saves that. One cell takes about .04 seconds. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

The long numbers of the cells, 92 percent of all text, were found once by a program in double precision: least-squares fits through the solution at Chebyshev nodes of the box. `program/cells.cpp` makes the same fits again from the box and a start for the solution, more exactly than double precision, in a fixed order of plain operations, so every machine gets the same whole numbers. `data/` holds only what is left: the differences between these and the published numbers, about 16 binary digits each, the rounding of the first calculation. With them every published number comes out exactly.

`data/charts.txt` has the equations of the 55 charts, `data/text_*.zst` the texts without the long numbers, `data/cells_*.zst` the packed cells, `data/index.tsv.zst` the place and the SHA-256 of every text. The files without cells are stored whole. The search that chose the cells is not part of this folder.

## Same bytes

All 42,779 files were written again with this program from the tables in `data/` and compared with the published list of SHA-256 sums of the Lean texts: every file is the same. This was done with two builds of `program/cells.cpp`, for processors with and without AVX-512.

`program/write_text.py` compares every text with its SHA-256 and stops with a message when another text comes out.

The heads of the files name the programs that wrote them first and their makers by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.
