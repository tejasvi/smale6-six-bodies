# Sheets of solutions in seven more families

A program with its tables. It writes 5,068 Lean files of input 35, byte for byte: all files of `H1bAsmXE<n>` (659), `P2G19F` (785), `P2R0WKN` (1,013), `R1E5P` (445) and `R1WP` (1,367), 537 of `H1bClusF` and 262 of `P2G01F`. Four more names (`H1bClusF.C1994.F0`, `.L`, `.QF18_298` and `P2G01F.QRefsV1`) are in the library.

## What the files say

Seven complex equations with two real parameters are followed over a box in the plane of the parameters, a cell. There are 331 cells here. A solution that moves with the parameters is a sheet. For every sheet the cell is cut into tiles, and over each tile a cubic polynomial in the two parameters stands for the solution.

* `S<k>` (1,598 files): up to 600 tiles, 479,785 in all. Each tile is one whole number that packs 455 others: the small box, the cubic model, an approximate inverse of the matrix of derivatives with entries linear in the parameters, the radii of the tube. The kernel computes a test on each tile (`tileOk`) and it answers yes.
* `F<k>` (318): fold boxes, 37,689 in all. In such a box two solutions meet. Each is one whole number that packs 219 others; the kernel computes the test `fpcOk` on it.
* `T<k>` (1,198): the trees that cut a cell into tiles, one for each sheet: the tiles fill the cell and fit together (`ptreeOk`).
* `Q<a>_<b>..` (1,293): one tree over the cell for the two solutions a and b together: fold boxes where they meet, two ordinary tiles elsewhere. The parts hold small trees and the tests along the cuts.
* `L`, `QF<a>_<b>`, `Cell` (661): the lists of the tiles and of the fold boxes of a cell, and the cell as one object.

`MAP.tsv` has a line for each kind of file.

## Use

    bash make.sh MODULE OUT                                 one file
    python3 -B program/texts.py -l NAMES OUT PROCESSES      a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What is computed and what is stored

* **The tiles are computed.** `program/tiles.py`, `exact.py`, `series_plain.py` and `small_inverse.py` are the programs of the folder `solution-sheets-near-a-corner-of-two-parameters`, not changed in any byte; the equations and the form of a tile are the same there. A tile has some 440 numbers that follow from its box and from the solution at its centre. The table keeps the box, the solution at the centre as a small difference to the true solution, which the program finds with Newton's method from the cubic model of a tile next to it, the radii, and the few numbers that differ in the last place: 334,834 of some 210 million. For 13,090 tiles where Newton's method in double arithmetic did not settle, 60 digits were used, and the program does the same.
* **The fold boxes are stored.** Their numbers stand in the tables as they are (`program/folds.py`), only without the zeros at the end of each number, seven bits a byte.
* **All other files are stored** as they are; so is the text around a list in `P2R0WKN` and `P2G01F`, where it is not the usual one.

The cells were cut into tiles by a search that is not part of this folder. Nothing depends on it: Lean checks every tile, and the trees say that nothing is missing.

The texts have 5.1 GB, the tables 77 MB. `data/` has 27 blocks of neighbouring files, each in three parts: `<block>_texts.xz` (the names with their kinds, the stored texts), `<block>_tiles.xz` (the numbers of the tiles), `<block>_folds.xz` (the fold boxes, in binary). `data/index.xz` says in which block a file stands.

## The same bytes on every machine

The first computation of the tiles used numpy, and the last digits of its small matrix products and inverses depend on the instructions that the library OpenBLAS chooses for a processor. 1,138 files `S<k>` were computed with AVX2 instructions, 460 with AVX-512; the kind of a file (`H`, `h` or `S`, `s`) says which. The programs write out the steps of the library for both in plain double arithmetic. So neither numpy nor a special processor is needed.

All 5,068 files were written from these tables alone and compared with the SHA-256 of the published list: all are right. 111 of them, among them the largest of every kind, were written again under Debian 13 with its own Python 3.13, and 24 with tiles once more with the fused and the AVX instructions of the processor switched off in the C library: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Heads

No head was changed: every text has the SHA-256 of the published list.

## Versions and time

Needs python3 and nothing else. We used 3.13 and 3.14. In versions before 3.13 `math.fma` is missing; the program then does these steps with fractions, some ten times slower (not tried with this folder). A file `S<k>` takes one to six seconds, any other less than one; all files some 40 minutes of one processor, with .1 GB of memory a process.

Lean 4.35.0. The option in the table was not looked up for these files. A file reads nothing while it is compiled and starts no program.
