# Sheets of solutions over 1,126 cells near a corner of two parameters

A program with its tables. It writes the 19,000 Lean files `HSHP.*` of input 35, byte for byte.

## What the files say

Seven complex equations with two real parameters are followed over 1,126 boxes in the plane of the parameters, the cells. The first parameter runs from 0 to 1/64, the second from 0.003 to 1/16. A solution that moves with the parameters is a sheet; over each cell there are some two hundred. For every sheet the cell is cut into tiles, and over each tile a cubic polynomial in the two parameters stands for the solution.

* `S<k>` (9,997 files): up to 300 tiles, 2,653,397 in all. Each tile is one whole number that packs 455 others: the small box, the cubic model, an approximate inverse of the matrix of derivatives with entries linear in the parameters, the radii of the tube. The kernel computes a test on each tile (`tileOk`) and it answers yes.
* `T<k>` (6,751): the trees that cut the cell into tiles, one for each sheet: the tiles fill the cell and fit together (`ptreeOk`).
* `L` (1,126) and `Cell` (1,126): the tiles of a cell as one list, and the cell as one object.

## The tables

* `data/tiles/<cell>.xz`: the files `S<k>`, one line a file. A tile has some 440 numbers that follow from its box and from the solution at its centre, and the program computes them again, digit for digit. They were computed in one of two ways. FIRST KIND: double arithmetic. The line keeps the solution at the centre as a small difference to the true solution, which the program finds with Newton's method from the cubic model of a tile next to it, and the few numbers that differ in the last place. SECOND KIND, 395,989 tiles: where Newton's method in double arithmetic did not settle, 60 digits were used: the solution at the centre and at nine more points of the box, the cubic through these ten points, the inverse at the centre and half its differences between the four neighbours, all rounded to multiples of 2^-80. Such a tile needs nothing but its box and a start. For both kinds the line keeps the box and the nine radii. That is some 80 bytes a tile in place of 2,500 packed.
* `data/texts/<cell>.xz`: all other files as they are.
* `data/sums.tsv.xz`: SHA-256 of every text.

The cells were cut into tiles by a search that is not part of this folder. Nothing depends on it: Lean checks every tile, and the trees say that nothing is missing.

## Use

    bash make.sh HSHP.C831.S2 out
    bash make.sh --all list_of_names out 8
    bash make_many.sh NAMES OUT 8     # the texts of all modules that stand in the file NAMES, one a line, with 8 processes

`python3` has to be in the `PATH`, no further package. Every text is held against its sum in `data/sums.tsv.xz` before it is written. One file `S<k>` takes one to six seconds (a tile of the second kind takes 16 thousandths of a second), the other files less than a second; with `--all` a cell is read once, and all files take a little over four hours of one processor. With a Python older than 3.13 (3.8 at least) the texts are the same, but a step that is missing there (`math.fma`) is done with fractions, some ten times slower.

## The same bytes on every machine

The first computation of the tiles of the first kind used numpy, and the last digits of its small matrix products and inverses depend on the instructions that the library OpenBLAS chooses for a processor. 385 cells were computed with AVX2 instructions, 741 with AVX-512; the first letter of a line in `data/tiles` says which (`H` or `S`). `program/series_plain.py` and `program/small_inverse.py` write out the steps of the library for both, in plain double arithmetic with the fused steps where the library has them. So neither numpy nor a special processor is needed. The second kind is computed in whole numbers (`program/exact.py`). All 19,000 texts were written by this folder with Python 3.13.5 on an AMD processor and compared with the list of sums: all the same. Sixteen files of both kinds were written on an Intel processor too, with Python 3.13.5 and 3.14.4: the same.

## Heads

The files have no comment.

## Compiling

Lean 4.35.0, `lean --threads=1`. A file reads nothing but its imported modules and starts no program. The files `S<k>` and `T<k>` set `Elab.async` to false themselves.
