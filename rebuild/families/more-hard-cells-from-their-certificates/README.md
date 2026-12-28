# More hard cells from their certificates

This folder writes 194,056 Lean files, byte for byte: the packages `PHEZL` (72,269), `PHEZ` (61,810), `PHEQ` (21,591), `PHLN` (20,433), `PHCQ` (6,643), `PHLF` (4,963), `PHEW` (1,179), `PHEF` (1,124), `PHEB` (1,029), `PHEX` (688), `PHEG` (575), `PHEV` (540), `PHEA` (530), `PHEC` (406) and `PHEY` (276). As packed texts they take 1.8 GB, here 49 MB. All of them stand below `CoreTopFinalV41`, the closing file of input 3. The folder `hard-cells-from-their-certificates` writes their larger sisters; the program here is the same with a few more forms of files.

    bash program/build.sh RUN                         once: a working copy, four small C libraries compiled
    RUN_DIR=RUN bash make.sh PHEZ828.E0050aq00 OUT    one file
    RUN_DIR=RUN bash make.sh PHEZ828 OUT              all files of a package
    RUN_DIR=RUN bash make.sh all OUT                  everything, on all processors (JOBS=n: on n)

Without `RUN_DIR` a working copy is made and thrown away.

## What a file says

A certificate (record `c<k>` of a module `MixTMCert<name>`) is a box in three real parameters with a certified solution of the equations over it. It has two lifts, A and B, for the two signs of a square root. For the lifts in this folder the usual tests did not end on that box. So the box was divided by halving; a place is named by its path, for instance `2-,1-,2+,0+`: direction and side. Each place got a record of its own and a search tree. A leaf of the tree carries whole numbers that show why no solution lies there, or that the solution is the known one; the kernel evaluates one test for each of some subtrees (`decide +kernel`).

* One file holds one or several places, or a whole lift with its places and their join (theorem `kill`).
* In `PHLN`, `PHCQ` and `PHLF` a place has a file `..D` with its definitions, files `..K<nn>` with the tests, and a closing file without a letter behind the place.
* Long files were cut. In `PHEQ` and some of `PHEZ` the parts are `..B` (definitions), `..P<nn>` (tests) and `..Z` (closing); in `PHEZL` and others of `PHEZ` they are `..d` (definitions), `..e<nn>`, `..q<nn>` (tests), and the rest stands under the old name. Which tests stand in which part was chosen by their weight, so the table lists their numbers.
* Files `..j` and `..join` put the places of one lift together.

Where a file has the theorem `kill`, it states `RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data b)`, where `b` (`false` or `true`) is the sign of the lift. `RG.RestBoxKillAll B` (module `RG.SpecV2`) says that no end of a curve of solutions has its gauge point in `B`, apart from three kinds of ends that it leaves out: isosceles ends (`CBG1.AnyIso`), ends of the Mono class of cell A (`Rc0cR1.MonoACond`) and ends with equal cubes (`RG.EqCubesAt`). Precisely: every other end with its gauge point in `B` satisfies `GBR9.Red9At`, that is, positive masses and the conditions of case (B) listed there do not hold together. `DQ1bBK.DFR.CellDF D b` is the cell: the points whose block part comes from a zero of the equations in the certified region over a point (ρ2, ρ3, s) of the box of the certificate, with the sign `b`, and whose last number rK (m4/m0 for an end) is s^2 with 0 < s ≤ 1.

`names/` lists which file is of which kind (`MAP.tsv`).

## How the files are written

Nearly every number of a file follows from three things: the certificate, the path of the place, and the shape of the tree. The tables hold these three and little more.

1. **Record of the place.** The program halves the box of the certificate along the path and follows the root with 60 digits from its centre to the centre of the place. The seed of the record (root and approximate inverse, 64 bits) is stored as a difference in the last binary places to the exact values; the radii are stored.
2. **Leaves.** For every leaf the table says only which program wrote it (one letter in the tree). The program cuts the polynomials along the path to the leaf and searches the leaf again.
3. **Text.** `data/forms.xz` holds the wording of the files with marks for everything that is calculated.

A file that joins places follows from its tree alone (`program/joins.py`, 7,358 files). 20 files stand as texts in `data/texts.xz`: joining files over single cells of a box. Of the 2.3 million leaves 471 are kept as texts.

## Does it depend on the processor?

The records and the tests in the leaves are whole-number calculations and come out the same everywhere. The searches use floating point to choose, for instance, the pieces of a cover. Two spots would hang on the processor or on the library; both are taken out (`program/portable.py`): a least squares fit is done by single steps in a fixed order, and third powers in a bisection are rounded exactly; the table holds the small differences to the numbers in the texts.

All 194,056 texts were also computed in a plain Debian 13 (Python 3.13.5, C library 2.41, g++ 14.2) and have the sums of `NEUTRAL_SUMS.tsv.zst` (`CHECK=1 LIST=1 bash make.sh all`, no fault). 631 files, chosen so that every kind of leaf occurs, were also written on our system under five settings of the kind of processor and the size of its second cache (AVX-512, AVX2, SSE; 256 KB to 2 MB); they were the same each time.

## Tests

The finished folder wrote all 194,056 files, and the SHA-256 of every written file is the one in `NEUTRAL_SUMS.tsv.zst` (Python 3.14.4, numpy 2.5.3, gcc 15.2, AMD processors with AVX-512). These are also the checksums of the packed texts of the release, which other programs had cleaned.

## Neutral head

The first comments `/-! .. -/` of a file are stored in the compiled file. In nearly all files the first comment named a program together with its folder; here that bracket, or the folder, is left out. Nothing else is changed and the number of lines is the same. `NEUTRAL_SUMS.tsv.zst` gives the SHA-256 of every text as it is written here.

## Needs

Python 3 (run with 3.13 and 3.14) with numpy, mpmath, sympy and python-flint; gcc and g++ 14 or newer; an x86-64 processor with AVX2; bash, zstd. No network. `make.sh` reads only this folder (`INPUTS.tsv`: none). Calls of `make.sh` may run side by side with one `RUN_DIR` and one `OUT`.

Time: a single file takes 3 to 10 seconds; all files together some 90 processor hours. Memory: about 0.3 GB once and 0.1 to 0.2 GB for each process.

Lean options: `-DElab.async=false`. Lean reads nothing but the imported files while it compiles these.

## Inside

* `make.sh`, `program/make.py`: find the files that are asked for and write them; `program/tables.py` reads the tables
* `program/cells.py`: a line of the table becomes the files of a group; `program/forms.py`: wording, trees, checks and the cutting of long files; `program/placenum.py`: the numbers of a place and of a leaf; `program/joins.py`: the files that join places
* `program/portable.py`: see above; `program/fastfrac.py`: exact fractions, faster than those of Python; `program/leaf_server.py`: one kind of leaf needs modules of its own and runs as a second process
* `program/chain/`: the search programs as they were used, in 37 folders. Comments were taken out by a program and names of folders made neutral; apart from the third powers the syntax trees of the Python files and the object code of the C files are unchanged. `@ROOT@` stands for the place of the working copy
* `data/certificates.xz`: name, width, degrees, box, root and inverse of the 22,641 certificates; `data/places.xz`: one line a group; `data/texts.xz`: joining files as data, and the files kept as texts; `data/index.tsv`: which packages stand in which block
* `CHECK=1 bash make.sh all OUT` writes nothing and compares every file with `NEUTRAL_SUMS.tsv.zst`; with `LIST=1` it prints the SHA-256 of each
