# More boxes of positions, closed by determinant trees

Four bodies stand in a plane, two of them at 0 and 1, the others at `(x3, y3)` and `(x4, y4)`; every pair of bodies has a sign, here rows 0 and 5 of a table of 27 patterns of signs. For 176 boxes of positions with sides 1/32 these files show that no configuration of the kind that has to be excluded lies in the box. A box is named by the row and four whole numbers: `i j k l` stands for x3 from i/32, y3 from j/32, x4 from k/32 and y4 from l/32 - 7/8.

The box is cut into halves, or made smaller on all sides where an equation allows it, until every part passes one of eight tests: a distance is too long, a determinant or a multiplier has the wrong size or sign, one term of a sum outweighs all the others, the sizes of the terms alone do not fit, or an 8 x 8 matrix can be inverted for all points of the part. The tests stand in the files `DefsV1` and `DomDefsV2` of the package `WSPSDet8R015` and in the package `WSPSDet9`; they are computed in whole numbers, and all that is made of the positions is a first order Taylor form (`Tm4.mk`: centre, four slopes, remainder).

20,297 Lean files with the prefix `WSPSKite`:

* `DataR0KiteW2AS..`, `DataR0ApKhW2S..`, `DataR0Kh17S..`, `DataR5Prio0S..`, `DataR5Prio0BS..`, `DataR5Excl16W1S..` (14,486): the lower parts of the trees with all their numbers, in units of 2^-24. A theorem `ok_<row>_<i>_<j>_<k>_<l><cuts> : Exists fun t => checkDomTree row box t = true` says that this part of the box has a tree that passes, and Lean's kernel computes it;
* `MidR..M..`, `CombR..S..` (137): the parts put together, up to the whole boxes: `sub_<row>_<i>_<j>_<k>_<l> : Exists fun t => checkSubrootDom row i j k l t = true`, 172 boxes;
* `R0ApH_15_26_15_27_D9M..`, `R0ApH_15_26_15_27_DMM..` (4,318) and `R0KhD9_<i>_<j>_<k>_<l>_M..` (1,029): the lower parts of four more boxes, the most of them in finer units, 2^-30 (`ok0 : BoxOK 0 box`: there is a tree that passes);
* `.._D9G..`, `.._DMG..`, `.._G..`, `.._Glue` (323): these parts put together;
* `ProofR0ApH_..V1`, `ProofR0KhD9_..V1` (4): the conclusion `C127T3.BoxKill W13 W34 0 i j k l` for each of the four boxes and for its mirror image. The same step for the other boxes stands in files of the library.

## How to write a file again

    bash make.sh WSPSKite.DataR0KiteW2AS0038 OUT
    bash make.sh all OUT 8

One file takes less than a second, a large one some seconds; all of them take some 20 minutes of one processor and 1.9 GB of disk.

Nearly all digits in the files are witnesses, and they follow from the box and a few choices: which test, which mass the others are compared with, which combinations of signs are left, in which order the bodies are taken. `data/tables/` (203 tables, 10 MB) holds the texts with marks in the place of the trees and of the shrunken boxes, and for each of the 175,560 trees a short code with these choices. `program/det_text.py` explains the code at its head and prints the texts, `program/witness.py` computes the numbers. Eight trees stand in the tables as they are, and so do the files that only put boxes together.

A witness is found in double precision and rounded; its error bound is computed exactly. The order of the operations is fixed, and square root and absolute value of complex numbers are written out (`program/plain_numbers.py`, with the notices of the libraries that they follow; the two functions after the GNU C Library stand in `program/from_glibc.py` under its licence, LGPL-2.1-or-later). So the texts do not depend on the machine. Two other families of the same kind are written by the same programs in the folder `boxes-closed-by-determinant-trees`.

Versions: Python 3.14.4 on glibc 2.43 (all files) and Python 3.13.5 on glibc 2.41 (all files too); no other package.

## What was compared

All 20,297 files were written again with the programs of this folder, on two kinds of system: every one has the SHA-256 of the list of the Lean sources. The program holds every text against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

## Where the trees come from

A search tried the tests on a box and cut it where none passed. That search is not part of this folder.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
