# Roots over parts of regions

A program with its tables. It writes all 112,510 Lean files of the package `WT1L.FQ.RG` byte for byte, and 263 more of the same kind that stand inside assembled files.

    bash make.sh WT1L.FQ.RG.c103011200_k1_97fc27b5 OUT        one file
    bash make.sh --all OUT 16                                 all of them, on 16 processors (97 GB)
    bash make.sh --sums OUT 16                                the same without writing them: OUT/sums.tsv with the SHA-256 of each

## What a file says

The masses are described by three numbers, rho2, rho3 and tau. Five cells of this space (135, 285, 325, 365, 1030) are cut into 13,183 parts; a file belongs to one part and to one class of the equations (`k0`, `k1` or `k2` in its name). `data/cells.tsv` holds the box of each part in the coordinates of the search: three lower and three upper ends, whole numbers in units of 2^-80.

For one or more solutions ("roots") over this part the file holds, each in a namespace of its own:

* `WT1L.FQ.RS`: five rectangles in the complex plane that belong to the root;
* `WT1L.FQ.LK`: certificates. The part is cut by a tree into small boxes, the leaves; for each leaf the kernel checks, in whole numbers, that one zero of the six equations of a chart exists over the whole leaf and moves continuously (theorems `k0`, `k1`, ..);
* `WT1L.FQ.L`: a test on each leaf (`cAll`);
* `WT1L.FQ.Rt`: the tree `t`, the leaves (`cf`, `cb`) and the theorem `root : WT1L.RootEx3P ..`. It says: for all positive rho2 and rho3 and all tau in this part, inside the window `WcDiagP 12 60 12`, there are complex numbers a2, Pv, e, s, d12, d13, d23 that satisfy the rows `MixRows`, the linear relation of the class between Pv and a2, and the condition of the branch, with e and s not 0; the block of distances that belongs to them lies in the union of the sets of the leaves (`treeImgD2`) and has the separation property `RootSepD2` with these rectangles;
* `WT1L.FQ.Kt` and `WT1L.FQ.Kz`: every block in this union, and every block in the set of its negatives, is dead or lies in one of the sets that are named as open (`kSR`, `kNR`). Dead (`RCLOC.BlockDead b`) means: if `b` satisfies the relations of a block and the ratio `bm5 / bm1` of its masses is real, then `r5 > 0` is impossible.

4,410 large roots are cut into several files that compile side by side: `.R` rectangles, `.P0`, `.P1`, .. certificates and their tests, `.D` the tree and the lists, `.F0`, .. the lemma of each leaf, `.A` the theorem on the tree and the theorem `root`, `.S0`, .. and `.Z0`, .. the tests of the leaves for `Kz` and `Kt`. The file with the short name imports them.

## How the texts are made

Most of such a text are the numbers of the certificates (`Ps`); in the 97 GB of these files there are 11,113,357 certificates. Everything else stands in `data/regions_*.zst` as it is, one root a line (JSON). The certificates are computed again:

* the box of a leaf follows from the tree, which stands in the text, and from the box of the part;
* `program/facecert.cpp` finds the zero over the centre of the box by Newton's method, then the slope, the inverse matrix and its derivatives, and the radii. The first leaf of a list has a rough start in the table, the next ones start from the leaf before;
* where a last digit differs from ours, the table holds the difference in units of the last place. 33,066 certificates (0.3 percent) are stored whole: most of them because the zero is not reached from such a start, the others because their box does not follow from a tree of the same root.

`program/regions.py` says at its head how a line of the table is read. `data/first.tsv` names the first root of each table file, `data/dag/` holds the equations of the charts.

## Versions

Python 3 (standard library only; tried with 3.13 and 3.14), `zstd`, and g++ for x86-64, because the program uses `long double` with 64 bits of mantissa and `__float128`; the first call compiles it, into a folder of the temporary directory (`TMPDIR`), never into this one. All steps are written out in a fixed order and avoid what processors of different makers round differently, so the digits do not depend on the processor. One file takes about a second, mostly to unpack its table; all files together took 7 minutes with 64 processes on a busy machine.

Tested: all 112,773 texts were written from this folder alone and compared with the SHA-256 of the texts that were compiled: on an AMD machine 112,773 equal, 0 different; on an Intel machine 112,773 equal, 0 different.

The texts were compiled with Lean 4.35.0 and the options `--threads=1 -DElab.async=false -Dlinter.all=false`. The comment at the head of a text names the programs that wrote it; it is stored in the compiled file and stays as it is.
