# One solution over closed sets of masses in the outer band

One program writes the packages `LFT1`, `LFZ`, `LFK`, `LFU` and `LFS` of input 33 (12,270 files, 5.1 GB of text out of 30 MB of data).

## What a file says

Each file belongs to one solution of the equations and to one closed set of masses `1, m1, m2, m3`. In a name, `Z1423` is the number of the solution; what follows names the part of the mass set and the chart, that is the scaling of the ten unknowns that is used there (`LawT`, `LawU`, `F17II`, `Q85b`, `L1`, ..). Some of these sets are unbounded: `m2` and `m3` run to infinity.

* `<set>c00`, `<set>c01`, .. (7,313 files): up to twelve cells each. A cell is a small box of the three parameters by which the masses enter the chart. Over the box the solution is given as polynomials with an approximate inverse and radii, all as whole numbers; `chk` says that a test in whole numbers passes, `ok` that the cell may stand as a leaf in the tree: over every mass of its box there is exactly one solution within the radii.
* `<set>w00`, `<set>w01`, .. (3,831): tests at the walls between cells (`inclG`): the tubes on both sides hold the same solution.
* `<set>`: the tree of all cells of the set. `piece`: the union of the tubes, a closed set, holds exactly one solution over every mass of the closed set of masses. `kill`: a property of that solution (`T1P`) that the files above use.
* `<set>k00`, .. (305) and `<set>H` (77): such a property (`TriHoldQ` or `T1P`) for the cells one by one, and for the whole set.
* The others (names with `J`, `UP`, `UF17` and some more): the same two statements for a set that is united from two or more such sets over neighbouring mass sets, in one chart or in several, or that is given in one file.
* Three files, `LFZ.Z1419LawTB`, `LFZ.Z1427LawTB` and `LFZ.Z1428LawTB`, are about one fixed mass: the solution exists there, lies in the tube of its set and in a small box of the unknowns.

Every test is integer arithmetic, checked by the kernel (`decide +kernel`).

## How it is called

    bash make.sh LFT1.Z1420Ub01LawTc02 OUT
    bash make.sh all:LFZ.Z0302 OUT
    bash make.sh --list

`make.sh` writes `OUT/LFT1/Z1420Ub01LawTc02.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` with its standard library (3.11 or later; `PYTHON=..` names another one) and a C compiler, nothing else, and it reads nothing outside this folder (`INPUTS.tsv`: none). One file takes one to a few seconds.

* `program/make.py`: finds the module and writes it: the short text of the file is stored, with a mark in place of the long numbers of its cells.
* `program/cells.py`: the long numbers of one cell, which are nearly the whole text: Newton steps from the start point, the solutions at the 729 or 1331 nodes of the box, polynomials through them, an approximate inverse, everything rounded to whole numbers.
* `program/numbers.c`: the steps in double precision, in a fixed order. The order is the one of OpenBLAS and, for absolute values, of NumPy; the notices of both stand in the head of the file.
* `program/charts.py`: the ten equations in the 35 charts.
* `data/<package>.<chart>.xz`: a line for every file: its short text, and for each cell the kind of digits and the start point (ten complex numbers). For a cell of a tiling the start point comes from the search that found the cells; a small cell on a wall between two others starts from the value of a neighbour's polynomials there.
* `data/matrices.xz`: the constant matrices of the fit. `data/short.xz`: the files without cells, the unions, and 32 files of cells for which one start point is not known; they are stored as they are.

The search that cut the mass sets into cells, and the search for the trees, are not part of this folder. A wrong number in the data cannot give a wrong theorem: Lean tests every cell again.

## The same bytes on every machine

The polynomials are fits in double precision. They were first made with a matrix library on three kinds of processors, and the last digits of such a library depend on the processor: in which pieces a long sum is added, which products are rounded alone. `numbers.c` does every step in the order that belongs to each kind, and `matrices.xz` holds the constant matrices for each kind, so nothing depends any more on the processor, on a library or on its version. The kind of each cell is written in the data (`a`: AMD with AVX-512, `b`: Intel with AVX-512, `c`: without AVX-512).

Before the first cell the program solves a few small systems and holds the results against a sum. If a compiler changes the order of the operations, it says so and stops with code 3.

**Tested.** Every one of the 12,270 files was made with this program on an AMD processor (Zen 4) under Python 3.13.5 and has the published SHA-256; it takes 37 minutes of one processor in all. One file in twenty, 618 from all tables, was made once more with a build that uses no fused instruction of the processor: the same bytes.

## Compiling

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing but its imported modules. The head of every text names its first maker and program in short; these names mean nothing beyond that.
