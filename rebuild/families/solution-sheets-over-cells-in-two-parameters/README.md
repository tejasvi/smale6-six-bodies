# Sheets of solutions over 263 cells in two parameters

A program with its tables. It writes the 32,240 Lean files `HpG354P.*` of input 35, byte for byte.

## What the files say

Seven complex equations with two real parameters are followed over 263 boxes in the plane of the parameters, the cells. A solution that moves with the parameters is a sheet; over each cell there are many. For every sheet the cell is cut into tiles, and over each tile a cubic polynomial in the two parameters stands for the solution.

* `S<k>` (11,575 files): up to 600 tiles, 5.46 million in all. Each tile is one whole number that packs 455 others: the small box, the cubic model, an approximate inverse of the matrix of derivatives with entries linear in the parameters, the radii of the tube. The kernel computes a test on each tile (`tileOk`) and it answers yes.
* `F<k>` (1,943): certificates for the places where two solutions run together, up to 128 a file, with their test (`fpcOk`).
* `T<k>` (3,004): the trees that cut the cell into tiles, one for each sheet: the tiles fill the cell and fit together (`ptreeOk`). `Q<pair>_<number>` (14,663), `QF<pair>` (101) and `Q<pair>` (101): the same for a pair of sheets that run together, with tiles and certificates as leaves.
* `L` (263) and `Cell` (263): the tiles of a cell as one list, and the cell as one object. `Node` (65): the cell together with the tubes of its pairs. `E.<cell>_<cell>` (262): the sheets of two neighbouring cells matched at a common point.

The program reads nothing outside this folder.

## The tables

* `data/tiles/<cell>.xz`: the files `S<k>`, one line a file. A tile has some 440 numbers that follow from its box and from the solution at its centre; they were computed in double arithmetic, and the program computes them again, digit for digit (`program/tile_numbers.py`). So the line keeps only: the box of each tile, the solution at its centre (as a small difference to what a few Newton steps find from the cubic model of a tile next to it), the radii, and the few numbers that differ in the last place. That is some 70 bytes in place of 5,700 for a tile. The form of a line stands at the head of `program/tiles.py`.
* `data/texts/<cell>.F.xz` and `data/texts/<cell>.rest.xz`: all other files as they are.
* `data/sums.tsv.xz`: SHA-256 of every text.

The cells were cut into tiles by a search that is not part of this folder. Nothing depends on it: Lean checks every tile, and the trees say that nothing is missing.

## Use

    bash make.sh HpG354P.C108.S100 out
    bash make.sh --all list_of_names out 8

`python3` has to be in the `PATH`, nothing else: no numpy, no compiler. One file `S<k>` takes one to three seconds, half of it for reading the table; with `--all` a cell is read once, and all files take some four hours of one processor. The other files take a second or less. Python 3.13 or newer is meant: it has the fused step `math.fma`. An older one works too, with exact fractions in its place, and is many times slower.

Every text is held against `data/sums.tsv.xz` as it is written; if one differs, the program says its name and ends with 1.

## Same bytes on every machine

The numbers of a tile were first computed with numpy, and the last digits of a linear system solved by its library OpenBLAS depend on the instructions of the processor. The files come from two kinds of machines; the first letter of a line in `data/tiles` names the kind: `H` (AVX2, 8,822 files) or `S` (AVX-512, 2,753 files). `program/small_inverse.py` and `program/tile_numbers.py` write out every step of both kinds, the fused ones as well, in plain double operations. The order of these steps is that of OpenBLAS (BSD 3-clause licence, `program/LICENCE_OpenBLAS.txt`). So neither numpy nor a certain processor is needed, and the bytes are the same everywhere; where the C library rounds the fused step wrongly on an old processor, the program sees it and takes exact fractions, which is slower. All 32,240 texts were written by this folder and have the SHA-256 of the list of the Lean sources.

## Heads

The files `E.*` and `Node` begin with a comment that names the program that printed them; these short names have no other meaning. The other files have no comment.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The files set `Elab.async` to false themselves, all but `L` and `Cell`.
