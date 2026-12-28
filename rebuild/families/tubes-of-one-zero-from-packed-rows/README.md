# Tubes over boxes of two parameters, from packed tiles

14,123 modules of input 35, all names that begin with `K4P2P.`, in 47 cells. The program writes each Lean text again, byte for byte.

    bash make.sh K4P2P.C10157A.B0 OUT        one text (3 seconds, most of it for compiling; the next ones less than one second)
    bash make.sh all OUT 48                  all of them, 44 GB, with 48 processes
    bash make.sh sums OUT 48                 no texts, only OUT/sums.tsv with the SHA-256 of each (90 seconds)

It reads nothing but its own folder. It needs python3 (nothing else) and a C++ compiler. Tried on two kinds of x86-64
processors with g++ 15.2 and python 3.13 and 3.14. Every text is compared with its published SHA-256; the end code is 3 when one differs.

## What the files say

The system is `F7_poly`: seven equations for seven complex unknowns, with two real parameters x2 and x3.

* `S<n>` (7,083 files): a list `D` of at most 600 whole numbers and the theorem `ok : D.all (tileOk false) = true` (4,903 files) or
  `ok : D.all (tileOk true) = true` (2,180). Each number is a packed tile: a small box of the two parameters, a tube round one solution over
  it, and what is needed to check it. `tileOk` unpacks it into 455 integers in the unit 2^-80 and runs the test `checkTileHybR3`, with `true`
  also `checkD0D1Nz`. 4,234,546 tiles in all.
* `F<n>` (2 files): `ok : D.all fpcOk = true` for 54 packed certificates of small boxes on which two solutions meet.
* `L` (47): `hS : ShardsOk Ls fl`, all lists of tiles of a cell pass. `QF` (47): `hF : FShardsOk Lf`, the same for the lists of the files `F<n>`.
* `B<n>` (2,457): trees of cuts. A leaf names two tiles over the same small box, or one certificate of a file `F<n>`. For each of 16,775 trees
  stand two theorems: `pc<k>_ok`, the tree passes its check (the leaves have the boxes that the cuts give, and at every cut the
  neighbours pass a seam test), and `pc<k>_valid`: `ValidTubeIS` for the rectangle and the tube of the tree. That is: the tube is closed; over
  every pair of real parameters it holds finitely many solutions of the system; for every pair in the rectangle and every solution in the tube
  over this pair, the tube holds all points near that solution that stand over the rectangle; and every solution in the tube has the
  property `KillPredRealWInScope`, the exclusion that the proof of input 35 uses.
* `PS<n>` (4,487): parts of such trees, only with the theorems that they pass their checks.

`H2bP2FinalV1` uses them, by way of the files of the same package, `P2E1..` and `K4P2S`.

## How the numbers of a tile come back

Kept are the box, the solution at its centre, the two radii, the seven scales (as differences to the size of the solution) and eight small
numbers. The other 420 of the 455, a polynomial of degree three for each unknown and the inverse matrix with its slopes, are computed again:

1. `program/programs.txt` holds the equations and their derivatives as straight-line programs (blocks P, C and L of F7; the other blocks
   belong to other charts and are not used here). `program/charts_to_programs.py` wrote them.
2. `program/tile_numbers.cpp` takes the inverse of the matrix of derivatives, then the polynomials degree by degree, then the slopes. It writes out
   the order of operations of numpy's matrix routines (OpenBLAS), by which the tiles were found, in plain double steps, for both kinds of
   processors that were used; one number a tile says which (licence notice in the head of the file). No numpy is needed, and every processor
   with a fused multiply-add (since about 2013) gives the same integers.
3. The text keeps the solution only to 2^-80. Where a part of it is nearly zero, a few entries of the inverse come out differently; the
   difference is kept, in units of the last place.

`data/blocks.xz` holds 1,765 blocks, one after another (an ordinary .xz file). The parts of a block are: the names, the texts around the
tiles with one mark for each tile, and the columns of the kept numbers, digit by digit in base 128. `data/index.tsv` has the first module, place,
length, number of modules, number of rows and lengths of the parts of each block. 467 MB in all, 105 bytes a tile; the texts have 44,275 MB.

A difference cannot make a wrong tile right: the kernel tests the integers of the text, not where they came from.

## Tested

All 14,123 texts were made from this folder and compared by SHA-256 with the texts that were compiled: all equal.

## To compile them

Lean 4.35.0. `set_option Elab.async false` stands in the texts (not in the files `L`). A file reads nothing but the modules that it imports and
starts no program. The largest text has 6.3 MB. The texts have no comments.
