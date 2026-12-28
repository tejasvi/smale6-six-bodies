# Tubes around single solutions in three classes of charts, from boxes and start values

This folder writes the 6,235 Lean files of the packages `M2G0`, `M2G1` and `M2G2`. They are read by the packages `SLPR`, `EKSL`, `S0DQ`, `VOCT`, `MF2C1` and others in input 3 (`CoreTopFinalV41`).

## What the files say

| files | number | content |
|---|---|---|
| `M2G<k>.<set>B<number>` | 5,991 | up to 25 tubes each, 145,155 in all. A tube belongs to a chart, that is a form of the equations in 6 complex unknowns (in the sets `C0P`, `C1P`, `C2P` 12), and to a box of three real parameters. It has a polynomial centre for every unknown, radii, and an approximate inverse of the derivative, all in whole numbers. `tube`: over every point of the box the equations have exactly one solution within the radii. `loc`: this solution lies within the smaller radii `rinN`. Both follow from one test in whole numbers that Lean's kernel computes (`check_row_rin`) |
| `M2G<k>.Chart...` | 244 | the equations of a chart as a straight-line program |

The three packages belong to three classes of the equations; the name of a set stands for a part of the region that the tubes cover.

## How to call it

```
bash make.sh M2G2.N2S9B00041 OUT                              # one file
python3 program/write_all.py data OUT 16 'M2G0\.C0S.*'        # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                        # writes no text, only compares all 6,235 SHA-256 sums
```

It needs Python 3.8 or newer without packages and a C compiler (`cc`, or `CC=` another one), which builds `program/numbers.c` and `program/row_test.c` at the first call into the temporary folder; `CELLS_LIB=` names a folder that holds `numbers.so` and `row_test.so` already. A tube takes about .05 seconds, a file one or two, all 6,235 files (10.9 GB of text) five minutes with 46 processes. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

Stored are, for every tube, its box, its chart and one start value for the solution at the middle of the box (`data/tubes`, 10 MB), the texts of the charts (`data/charts`), and the constant matrices of the fit (`data/fit.xz`). These are the results of a search that is not part of this folder.

Everything else in a file follows from them (`program/tube_numbers.py`): Newton's method gives the solutions at 729 or 2,197 Chebyshev nodes of the box, a least-squares fit gives the polynomials, and the test in whole numbers gives the radii. The numbers do not have to be believed: a wrong one would make Lean's kernel refuse the file.

## Same bytes

All 6,235 files were written again with this program from the tables in `data/` and compared with the published list of SHA-256 sums of the Lean texts: every file is the same.

The polynomials were first computed in double precision with a matrix library whose last digits depend on the processor. Two kinds of processors were used, and the tables name the kind for every file. `program/numbers.c` does every step in the order of each kind, so the digits are the same on every machine. Before it writes, the program tries this once; when the compiler or the C library of a machine changes the digits, it stops and says so. `program/write_text.py` compares every text with its SHA-256.

The heads of the files name the programs that wrote them first and their makers by short names. These names have no other meaning.
