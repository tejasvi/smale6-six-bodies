# Trees that empty 32 boxes of positions

Four bodies stand in a plane, two of them at 0 and 1, the others at `(x3, y3)` and `(x4, y4)`; every pair of bodies has a sign, here one pattern of signs (row 1 of a list of 27). For 32 boxes of positions with sides 1/32 these files show that no configuration of the kind that has to be excluded lies in the box. A box is named by four whole numbers: `i j k l` stands for x3 from i/32, y3 from j/32, x4 from k/32 and y4 from l/32 - 7/8. The statement that follows from a file `Comb..` is `C127T3.BoxKill W13 W34 1 i j k l`, by the library file `WSPSDet8R015/DomSoundV2.lean`.

The box is cut into halves, always across its longest side, or made smaller on all sides where an equation allows it, until every part passes one of the tests of the library files `WSPSDet8R015/DefsV1.lean` and `DomDefsV2.lean`: a distance is too long, a determinant or a multiplier has the wrong size or sign, one term of a sum outweighs all the others, or, for every choice of the signs of four square roots, a system of eight linear equations has no solution but zero. The tests are computed in whole numbers at scale 2^24; positions and all that is made of them are first order Taylor forms (`Tm4.mk`: centre, four slopes, remainder).

11,675 Lean files with the prefix `T85G1R1`:

* `DataGA16S0000` to `DataGA16S11642` (11,643): the lower parts of the trees with all their numbers, up to 32 leaves in one theorem. `b0 : ExistsDomBoxes 1 [box, ..]` says that every box of the list has a tree that passes, and Lean's kernel computes it (`by decide +kernel`);
* `CombGA16S000` to `CombGA16S031` (32): one file for each of the 32 boxes, the upper part of its tree; theorem `ok_1_i_j_k_l`.

## How to write a file again

    bash make.sh T85G1R1.DataGA16S0006 OUT
    bash make.sh all OUT 16

One file takes three seconds, a large file `Comb..` up to a minute; all of them take some two hours of one processor (the last number says how many processes), and 2.9 GB of disk.

Nothing is stored but the shape of the trees: `data/trees.txt.xz` (136 KB) has one line for each of the 32 boxes, with a letter for each of the 427,005 nodes (0 to 3: cut across this side; C: made smaller; L: leaf) and a weight for each of the 138,308 leaves, by which the leaves were packed into files. `program/write_file.py` walks down the tree, and `program/witnesses.py` finds for the box of every leaf the first test that it passes, with all its numbers: approximate roots, quotients and inverses are guessed in floating point, rounded to 24 binary places and tested in whole numbers, as the kernel tests them again.

## The last digits

All numbers in the files are whole numbers, rounded from floating point with more than twenty binary places to spare, so the last digits of a processor or a C library do not reach them; the one operation in which C libraries differ, the length of a complex number, is written out in `witnesses.py`. No numpy, no compiler.

Versions: Python 3.14.4 on glibc 2.43 (all files) and Python 3.13.5 on glibc 2.41 (all files too). Python has to be 3.12 or newer.

## What was compared

All 11,675 files were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean needs one to four minutes and up to 25 GB of memory for a file `Data..`.
