# tiles-discs-and-boxes

Lean texts of 589 tiles, 1,115,444 files (names `MMA_p..`, `MMA_m..`; inputs 24 to 27). A tile is a disc in the plane of a = u2^2 over a small square of two masses and a window of T = t^3 (t, u2 and the masses are coordinates of a point of the leading system). Most of these discs lie around a double root of the leading system, or are rings and pieces around it; 71 small ones make up the middle of one box. The name begins with the box of masses: `m09p08` is the box (-9, +8). The program writes every file again **byte for byte** (what was compared stands below). It reads nothing from outside of this folder.

## How a file is made

`bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. `MODULE` may also be the name of a tile (`m07p01R40`), then all its files are written, and several names may stand in one call: `bash make.sh MODULE OUT MODULE MODULE ..`.

The class files (`.._b<k>`, `.._n<k>_<j>`, `.._n<k>_P`, `.._n<k>_x`; 1,032,210 files, some 5.2 million tubes) are computed:

1. `data/classes/<tile>.json.zst` holds the numbers of the tile, the options of its run, the tree of its cells, and for each file the cells, the classes, their charts and start values with as many digits as the tube asks for (5 and more). Nothing is searched. `data/start/<tile>.json.zst` holds the 120 solutions at the start point of the tile.
2. `program/tile_engine.py` moves the 120 solutions by Newton steps from the start point to the first square and from there down the tree of the cells, all classes that are still open in a cell together, in the order of the program that planned the tile; so the start of every tube has the same last digit. A cell in which no real time occurs passes its classes on without a move. Where two names ran onto one solution, the planning program's own repair is run again, over the same portions of names. Below a cell whose plan was taken up again later, the open classes come once more from the first square through every cell between. Where a followed value is not the solution that the table names, or the cell stands in no tree, the value of the table is polished and used.
3. `program/planners/planner_<n>.py` are the editions of the planning program (their functions, without the search). `data/editions.tsv` says which one wrote a tile: its first column is the 16-digit mark in the head of the file `.._G`. For 13 of the 37 marks another edition of the same program stands in the place of the one that ran. The planner fits the tube around the solution, proves it in whole numbers and finds the sign that excludes it.
4. `program/closed_checks.py`, `program/library_names.py`: later steps on the text (faster checks, names of the library).

The other files are printed from texts that stand in `data/trees/<tile>.json.zst`: the tree files (`.._S<k>`, `.._V<k>`, `.._T`), the heads (`.._G`, `.._H`), the cells of the classes at infinity (`.._n<k>_i`) and 208 class files for which the program writes other last digits or stops; `data/class_files_as_texts.list` names them. As far as we looked, the last bits of the arithmetic decide there, by the choice between two charts or by the rounding of a number: of 43 files that we tried, 21 come out right with the kernels of OpenBLAS for AVX-512. `make.sh` takes the kernels for AVX2, which run on more processors.

Lean itself reads no data file and starts no program while it compiles these files.

## What is needed

* Linux on x86-64 with AVX2, `zstd`, a C compiler (gcc) and the headers of Python. The C parts (`program/fast`) are built at the first call, once, into a folder `TILE_BUILD-<sum of the sources>` (default: in the place for temporary files; `PYTHON` and `CC` name other programs). They use strict arithmetic. Without them the last digits of some files are others, so `make.sh` stops when they are not in place.
* Python 3.13 or 3.14 with numpy 2.5 and mpmath 1.3; no other library. The comparison below ran on Debian 13 with glibc 2.41, Python 3.13.5, numpy 2.5.5 and mpmath 1.3.0, on processors of AMD. Another line of numpy may give other last digits; `make.sh` says so then and ends with code 3. The program checks every tube in whole numbers before it writes it, so such a file would still be a certificate, but its sum would not be ours.
* `make.sh` sets one thread, `OPENBLAS_CORETYPE=Haswell` with a second cache of 1024 KB, and switches the AVX-512 paths of numpy off. So the program runs on every processor with AVX2 and writes the same digits there.

## Time

A class file (some 5 tubes) takes about 5 seconds when it is asked for alone. A whole tile in one call is cheaper than single files. For all files: about 1,000 processor hours.

## What was compared

All sums are those of the list of Lean sources of the release (SHA-256 of the text).

* **Every file.** The programs wrote each of 1,032,415 class files once (Debian 13, two kinds of AMD processors): 1,032,210 have the sum of the list. The other 205 stand as texts in the data since then, beside three that were known before. All 83,234 stored texts, printed by `make.sh`: each has its sum.
* Python 3.14.4, numpy 2.5.3, glibc 2.43: 1,120 of 1,120 files drawn by lot.
* A processor of Intel: 205 of 205 files of 41 tiles. Nothing but numpy and mpmath beside Python: 180 of 180 files of 60 tiles.
* The last edition once more, three files of every tile with class files, through `make.sh`: 1,749 of 1,749.

Compiled with `lean -j1`, no other option.

The heads of the files `.._H` keep the short names of the programs that proved the elements.
