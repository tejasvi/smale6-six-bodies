# Trees of enclosures from their roots

132,411 Lean files of seven packages, 104 GB as texts. The program writes them again byte for byte out of 0.85 GB of tables: the texts without their long numbers, and for each tree its box, its split pattern and the solution in the middle of the box with ten digits. It is the same computation as in `mass-boxes-sheet-trees`; there the layout of the files follows one rule, here the packages come from several writers, so the texts without numbers stand here as they are.

## What a file says

Over a box in the masses `m2`, `m3` (`m1 = 1`; the mass `m5` follows from the solution) the solutions of a system of six polynomial equations in six complex unknowns are followed. The box is split into quarters, these again, until on every leaf one quadratic polynomial in the masses for each unknown, an approximate inverse of the Jacobian and six radii pass a Krawczyk test in integer arithmetic. Leaves that touch agree on their common edge. In six of the seven packages a second test shows one of these things (`kill code`): 1 the enclosed solution is real, and only solutions that are not real are in question here; 2 the square of its mass `m5` is not real; 3 the real part of that square is not positive; 4 a determinant (`detMs`) is not 0; 5 that determinant divided by `m5` is not 0; package `C143L1b` has one more kind (code 6 and above, `tm2h_killProd`). `C143NRS1E` has the Krawczyk test alone. The kernel repeats all of this by computing one boolean function on the numbers.

A part of the files (`C143S1b.LK..`, `.LF..`, `C143L1b.PX..`) looks at single mass points: boxes of width 0.

## Data

* `data/skeletons.tar.zst`: each text with the byte 1 in the place of every packed number.
* `data/trees.tsv.zst`: key, chart, box (middle and half width in both masses, units of 2^-60), pattern, solution in the middle (twelve real numbers). Keys: `s|package|box|number` for a tree that is spread over several definitions or files, `c|module|definition|place` for a term of a list. Pattern: `S` = split into quarters (lower left, lower right, upper left, upper right), else one letter a leaf, `a` + 3 * kill code + class of the inverse (0 constant, 1 linear, 2 quadratic); a `!` before the letter: the radii of the other of the two passes (see the head of `program/leaf_emit.c`).
* `data/single.tsv.zst`: key and a line for the program: `SET leaf` and its six radii in units of 2^-60 (151,164 leaves; 115,710 of them are single mass points, where the radii are a fixed small fraction of the value, for instance 4e-7, 1.5e-7 or 6e-8 of it), or `BEG path` and twelve numbers, a start for Newton's method at one node (four nodes in two very large trees, where the way down from the root would end at a neighbouring solution).
* `data/whole.tsv.zst`: key, pattern and all packed numbers of 804 trees (164,688 leaves) that this program does not give: trees whose numbers are all rounded to double precision, trees whose chart changes from leaf to leaf, single leaves whose inverse differs from the one of this program in its last digits, and trees of a few files where a number stands for another solution than elsewhere in the package.

The four tables are ordinary `.zst` files made of many blocks; the `.idx` files say where a block begins, so that one text is found at once.

    bash make.sh MODULE OUT                                  one file
    bash make_many.sh NAMES OUT [N]                          all files that are named in the file NAMES (one module a line), on N processes
    python3 -I -B program/fill.py --all PREFIX OUT           all files whose module name begins with PREFIX, one process

`make.sh` and `make_many.sh` compile `leaf_emit` once (gcc, FLINT 3, GMP); `zstd` has to be there. For more than a few files call `make_many.sh`: it computes every tree once for all files of its box, and up to 601 files hang on one tree.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, Python 3.14, and compared on processors of AMD and of Intel. The compiler setting `-march=x86-64-v3` belongs to it: the radii are computed in double precision. Two to seven milliseconds a leaf; most files take some seconds, a file that holds a piece of a very large tree up to half an hour (two trees of 131,000 leaves), because the whole tree is computed. All files together take some 90 processor hours with `make_many.sh`; one call of `make.sh` for each file would take 37 times as long. A process needs up to two GB of memory, for the largest box four. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

Every leaf: the 57,973,530 leaves of the 6,301,056 trees that are computed were held against checksums of the packed numbers in the Lean sources, and all agree; the leaves of the other 804 trees were read out of these sources. Every mark of the 132,411 texts finds its tree and its leaf in the tables. Every file: the program wrote all 132,411 files again; each has the SHA-256 of the list, the 42 with a neutral head the one of `data/new_sums.tsv`.

## What does not repeat to the byte

42 texts have a neutral head: a few words of a comment were taken out that mean nothing outside, the code and the number of lines are the same. `data/new_sums.tsv` has for each of them its module, the SHA-256 of the text as the program writes it, and the SHA-256 of the text that was compiled first. The other 132,369 texts are those that were compiled, to the byte.
