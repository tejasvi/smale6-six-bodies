# strip-tiles-meeting-points

Lean texts of 15,066 tiles, 5,000,283 files (names `MMA_V..`, `MMA_W..`; inputs 24 to 27). A tile is a disc in the plane of a = u2^2, over a small square of two masses and a short window of T = t^3 (t, u2 and the masses are coordinates of a point of the leading system); its centre moves linearly with the masses. The last file of a tile (`.._T`) says that no point of the leading system lies in it. The tile lies next to one of the points where solutions meet (names with V: meeting points at b = 1; names with W: at a = b). The program writes every file again **byte for byte**.

## How a file is made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. For a tree file (`.._S<k>`, `.._T`) all tree files of the tile are written; `MODULE` may also be the name of a tile (`Vp03m14P3djj1`), then all its files are written.

1. `data/` holds one line for each tile (`data/index.tsv` says in which file): numbers of the tile, the start point, the tree of cells, and for each file the cells, the classes, their charts and start values with as many digits as the tube asks for (5 and more). Nothing is searched.
2. `program/classes_at_a_point.py` computes the 120 solutions at the start point. `program/strip_engine.py` follows each class with Newton steps down the tree to the centre of its cell, in the same steps as the program that planned the tile, so that the start of every tube has the same last digit. If the followed value is not the solution that the line names, the start value of the line is used. For some files (field `u`) all open classes go down the tree together, with the planning program's own repair where two of them run onto one solution. Squares without a real time in the window are passed over on the way, as in the planning program; where a plan had been stopped and taken up again later, they were not, and the line names the cells for which this changes a digit (field `k`, 509 cells in 25 tiles).
3. `program/planner.py` (the functions of the planning program, without its search) fits the tube around the solution, proves it in whole numbers and finds the sign that excludes it. The products and tests in whole numbers run in C (`program/engine/model_product.c`), with the same integers as the Python functions beside them; what the C functions do not take goes through Python, and `TILE_C=0` switches them off.
4. `program/closed_checks.py`, `program/library_names.py`: later steps on the text (faster checks, names of the library).
5. `program/tree_files.py`, `program/tree_writer.py`: the tree files. The certificates for cells without a real time in the window are computed again. Two tree files keep the import line of a class file that none of their cells uses any more (field `i`).
6. A few files stand as texts inside of the tile's line and are copied out: the tree files of 50 tiles that were cut by another step, and 292 class files (see the end of this page).

Lean itself reads no data file and starts no program while it compiles these files.

`make.sh` reads nothing from outside of this folder (`INPUTS.tsv`: none).

## What is needed

* Linux on x86-64 with AVX2, `zstd`, a C compiler (gcc) and the headers of Python (Debian: `python3-dev`). The C parts (`program/fast`) are built at the first call, once, into a folder `STRIP_BUILD-<sum of the sources>` (default: in the place for temporary files; `PYTHON` and `CC` name other programs). They use strict arithmetic: the parts that ran in our runs and those built anew with gcc 15.2 gave the same digits. Without them the last digits of some files are others, so `make.sh` stops when they are not in place.
* Python 3.13 or 3.14 with numpy 2.5 and mpmath 1.3; no other library. Our runs: Debian 13, glibc 2.41, Python 3.13.5, numpy 2.5.5, mpmath 1.3.0, processors of AMD. The absolute value and the square root of a complex number end in another digit now and then where the C library is built for processors with fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form), whatever its version. `make.sh` asks for one such number; where it is not ours, it builds `program/same_digits_241.c` once, lays it in front of Python and asks again. Without it 3 of 204 files tried on such a system came out with a radius other in its last places, with it these three are ours again. Another line of numpy may give other last digits. The program checks every tube in whole numbers before it writes it, so such a file would still be a certificate, but its sum would not be ours.
* `make.sh` sets one thread, `OPENBLAS_CORETYPE=Haswell` with `OPENBLAS_L2_SIZE=1024` (the second cache of our processors), and switches the AVX-512 paths of numpy off, as in our runs.

## Time

A class file (some 5 tubes) takes about 6 seconds in a call of its own, 2 to 4 of them at the start, and 2 to 3 seconds when many files of a tile are written in one call. The tree files of a tile are written together: for half of the tiles in a few seconds, for the largest one (38,864 cells that need a certificate, .02 seconds each) in a quarter of an hour, for all tiles in about 60 processor hours. For all files: about 3,200 processor hours. A process needs half a GB of memory. `make.sh` takes the name of a tile, or several names (`make.sh MODULE OUT MODULE MODULE ..`), in one call.

## What was compared

Every one of the 5,000,283 files was written by the program of this folder and held against the list of Lean sources of the release (SHA-256 of the text): all have our sum.

The run over all files was made with the edition before this one; its program and data are the same bytes as these, but for `make.sh` (how it builds the C parts and what it asks of the C library) and the lines of three tiles. There the run found five class files that come out right only when their classes go together; the lines say so now (field `u`), and all 1,461 files of these three tiles were written again with this folder: all have our sum.

| what | files with our sum |
|---|---|
| all class files (`.._n<i>_<k>`, `.._b<j>`, `.._n<i>_x`) of the 15,066 tiles | 4,073,142 of 4,073,142 |
| all files `.._G`, `.._P`, `.._S<k>` and `.._T` | 927,141 of 927,141 |

This was done with the versions named above on processors of AMD. In other surroundings, on part of the files:

| surroundings | files with our sum |
|---|---|
| Python 3.14.4, numpy 2.5.3, a C library with other last digits (`same_digits_241.c` in front) | 2,970 of 2,970 |
| nothing but numpy and mpmath beside Python | 180 of 180 |
| a processor of Intel, with an earlier edition of the program | 60 of 60 |
| a second cache of 512 KB in place of our 1024 KB | 178 of 178 |
| a processor of AMD without AVX-512 | 11 of 11 |

**Classes that ran onto one solution.** The planning program moved all open classes of a cell together, and when two labels fell on one solution it repaired the whole set. This program moves every class alone, which is quicker; for 129,819 of 22,525,978 tubes that does not end on the solution that the line names, and the start is the value of the table, polished by Newton steps. All 77,222 files with such a tube, or with a cell that the finished tree no longer names, were looked at one by one: 75,009 come out right in this way; for 1,986 the line says that the classes go together, and they come out right then; 227 stand as texts in the data. 64 more class files carry an empty line where a cell had been taken out later, and one holds only import lines: texts as well. The run over all files found five more class files that come out right only with their classes together; their lines say so as well.

The heads of the files `.._G` name the edition of the planning program that made the tile (16 digits). Eleven editions made these tiles; the one in this folder writes the files of all of them.
