# Tubes of solutions covered by trees of squares

A program with its tables. It writes the 9,903 Lean files `W4E1Q.*` of input 35, byte for byte; `MAP.tsv` has one line for each kind, and every name
fits exactly one line. They stand below the theorem `GBC127B1.HpPkg1FinalV2`.

## What the files say

Seven complex equations with two real parameters are followed over 29 boxes in the plane of the parameters. Over each box there is a tube around a pair of
solutions that run together along a fold. The box is cut into small tiles; over each tile a cubic polynomial in the two parameters stands for each of
the two solutions, and near the fold a certificate holds both of them.

* `S<n>` (3,780 files): up to 600 tiles, 2.26 million in all. Each tile is one whole number that packs 455 others: the small box, the cubic model, an
  approximate inverse of the matrix of derivatives with entries linear in the parameters, the radii of the tube. The kernel computes a test on each tile
  (`c<i>`, `tileOkK`) and it answers yes; `ok` says so for the whole list (`tileOk`).
* `F<n>` (733): certificates for the places near the fold, where the two solutions run together, with their test (`fpcOk`).
* `Q0_1_<n>` (3,792): a part of the tree that cuts the box; a leaf names two tiles, one for each solution, or a certificate. The kernel checks the sub-trees
  (`R<i>_ok`, `K<i>_ok`) and that neighbours fit along their common edge (`.._strip`). `Q0_1`, `.._X<n>`, `.._R<n>`, `.._V` (1,511): the parts of one tree put
  together: the edges fit, and every leaf names a tile or certificate that was tested (`refs`).
* `L`, `QF0_1` (58): the list of all files `S` and of all files `F` of one tube, every one tested. `X` (29): the result for one box (`valid4`): the set that the
  leaves describe is a valid tube: it is closed, over every point of the box it holds finitely many solutions, no solution leaves it as the parameters move, and
  each of its solutions has the property `KillPredRealWInScope` (`WORDS.md`): a configuration in the range that the proof treats, whose solution lies in the tube, has
  real W2 and W3.

The program reads nothing outside this folder.

## The tables

* `data/tiles/<tube>.xz`: the files `S<n>`, one line a file. A tile has some 440 numbers that follow from its box and from the solution at its centre;
  they were computed in double arithmetic, and the program computes them again, digit for digit. So the line keeps only: the box of each tile, the solution
  at its centre (as a small difference to what a few Newton steps find from the cubic model of a tile next to it), the radii, and the few numbers that differ
  in the last place. That is some 110 bytes in place of 2,600 for a tile, 0.33 GB in place of 6 for the package. The form of a line stands at the head of `program/tiles.py`.
* `data/texts/<tube>.F.xz` and `data/texts/<tube>.rest.xz`: all other files as they are.
* `data/sums.tsv.xz`: SHA-256 of every text.

The boxes were cut into tiles by a search that is not part of this folder. Nothing depends on it: Lean checks every tile, and the trees say that nothing
is missing. The programs for the tiles are the same as in the folder `solution-sheets-over-cells-in-two-parameters`.

## Use

    bash make.sh W4E1Q.cDk00aaaaaz.S231 out
    bash make.sh --all list_of_names out 8
    bash make_many.sh NAMES OUT 60               the same for the file NAMES

`python3` has to be in the `PATH`, nothing else is needed; from version 3.13 on it is fast (the fused step stands in its library), older versions give the
same digits slowly. A file `S<n>`
takes one to two seconds; with `--all` the table of a box is read once, and all files take some three hours of one processor.

## Same bytes on every processor

The files were first computed with numpy, whose last digits depend on the instructions that its library uses. The first letter of a line in `data/tiles`
names the kind, `H` (AVX2) or `S` (AVX-512); the program does the same steps in the same order in plain double arithmetic, so it needs neither numpy nor a
certain processor. Every one of the 9,903 texts was written by this folder with python 3.13.5 and
has the SHA-256 of the list of the Lean sources.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The files `S`, `F` and most others set `Elab.async` to false themselves.
