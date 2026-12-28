# Cells of the mass ratios, second part

495,851 Lean files of the package `FWSG`: all files of 6,549 cells. (The program also writes 242 files of the library, charts and parts of the kit, that these cells import.) The folder `cells-of-the-mass-ratios` holds the other cells; its README says what a chart, a cell and a tube is. There a cell is made again from its tree of boxes and its approximate solutions. For the cells of this folder these were not kept, only the texts. So the texts were taken apart: the tables hold what does not follow from the box and the equations, and the program computes the rest and puts the text together again. Every text comes out byte for byte.

## What the files say

The kinds of files are those of the first folder: certificates `H..` with their numbers `L..`; certificates `Hk..` at points where two tubes are compared; the pieces `Gc..` and the joins `Jz..`, `Jg..`, `Jl..`; the tree of a cell `UZ.T..`, its joins `UZ.E..`, `UZ.X..`, `UZ.U..`, and `UZ.V..`: the tree covers the whole closed cell. Beside them:

* `Hf..`, `Fp..`, `Hy..`, `Rg..`: boxes in which two solutions meet in a fold: the certificate for both together, one part of the second test, the second test over the whole box, and the masses of the cell as half-spaces.
* `HZ..`, `LZ..`, `JZ..`, `JXZ..`, `KZ..`, `KSZ..`, `PZ..`, `OZ..`: the same steps in an earlier form, for the first solutions that were followed over many cells: certificates, their numbers, joins, the signs that choose one copy of the solution, and the statement for a whole cell.

## How the numbers of a certificate are kept

A certificate belongs to a box of three real parameters and to one, two or three solutions over it. It has two long lists: `cenSt`, the coefficients of 2N centre polynomials of degree 8, 165 each, and `ySt`, those of 2 N x N polynomials of degree 3, 20 each, an approximate inverse of the derivative (N = 10 unknowns for one solution, 20 for two, 30 for three). The two lists make up 95 percent of the texts. They were computed in double precision, as fits through the values at 11 x 11 x 11 nodes of the box (for the inverse in some certificates 6 x 6 x 6), and rounded to whole multiples of 2^-64. So they follow from the box, the equations and the solution, but for the rounding errors of that computation; and these depend on the last digit of the number from which Newton's method started. There are 3,105,977 certificates, of three kinds:

* 526,701 whose start is known. The table holds it, and the program repeats every step of the first computation as it was done, last digits included.
* 2,579,122 whose start is lost. It cannot be searched for: a change of one unit in the last place of one number alters more than half of the values at the nodes. Here the program computes the same sums to about thirty digits, where the start plays no part, and adds the rounding errors, which stand in the table: 15,000 bytes a certificate on the average, packed by an arithmetic coder.
* 154 for which no solution was found from the rounded start. Their numbers stand in the table as they are.

Everything else of a text stands in the tables as it is.

## How to call it

    bash make.sh FWSG.Ltzzc051isZ1157r6B0000 OUT                      # one file
    python3 program/write_module.py --list FILE OUT 8                 # all files named in FILE, 8 processes side by side
    python3 program/write_module.py --names                           # the names of all files

It needs Python 3.9 or later without packages, and a C compiler (`cc`, or the one named by `CC`), which translates the three C programs at the first call into the folder for temporary files. A file takes a quarter of a second on the average on one processor; all files together take about 43 processor hours and give 667 GB of text. A call for one file reads the index first (one or two seconds), so many files are best asked for in one list. Nothing is read outside this folder, no other text is needed, and while Lean compiles these files it reads and starts nothing.

## Why the digits are the same everywhere

The certificates were computed with numpy, some of them with a compiled kernel beside it. Their last digits depend on the matrix library behind it (OpenBLAS), which takes other routines on processors with AVX-512 than on those without, and on its version, which gives the constant matrices of the fits in six forms (`data/fit_a.xz` to `data/fit_C.xz`; the table of a certificate names its form). `program/numbers.c` writes out what the library does here, in both orders, in single operations with double precision, and `program/base.c` works with pairs of doubles in a fixed order. So every processor and every compiler that keeps to the rules of double precision gives the same digits (`-ffp-contract=off`, no `-ffast-math`).

## The tables

* `data/index.xz`: one line for each file: where its frame and its numbers lie
* `data/texts_NN.xz`: the frames, that is, the texts with a mark in place of every long list; blocks of some 8 MB
* `data/numbers_NN.gz`: for every file with certificates one block: a line with the kinds, the starts, the packed differences. Written with seven binary digits a byte
* `data/charts.xz`: the equations as short programs, 2,633 systems: one for each chart and for one, two or three solutions
* `data/fit_*.xz`: the constant matrices of the fits

Their forms are described in the heads of `program/write_module.py` and `program/coder.c`. The parts with the number 00 hold the three samples only. The parts from 01 on (`texts_01.xz` to `texts_03.xz`, `numbers_01.gz` to `numbers_22.gz`, 42 GB together) are listed with their sums in `DATA.tsv`; if they lie apart, they belong into `data/`. Without them only the samples can be written.

The heads of the texts name their makers by short names; they stand in the frames as they are.

## Tests

Every one of the 495,851 files, and the 242 files of the library, was written from this folder with Python 3.13, and its SHA-256 sum is that of the published list; this took 43 processor hours. 900 files, drawn by lot, were also written on a processor of another maker, and with the C programs compiled for processors without AVX-512 and for such that lack a fused multiply-add (there it takes ten times as long): the same bytes. The samples were written with Python 3.9 to 3.14.

Neutral head: after this comparison an hour of the day was taken out of the head of one file, `FWSG.T1BoxV1`. Nothing else in it changed; `data/new_sums.tsv` has its name, the sum of the listed text and the sum of the text as the program writes it now.
