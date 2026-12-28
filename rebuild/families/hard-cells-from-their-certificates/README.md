# Hard cells from their certificates

This folder writes 675,132 Lean files of the packages `PHEO`, `PHEOK`, `PHES`, `PHET` and `PHEU`, byte for byte. As packed texts they take 8.6 GB, here 75 MB. All of them stand below `CoreTopFinalV41`, the closing file of input 3.

    bash program/build.sh RUN                         once: a working copy, four small C libraries compiled
    RUN_DIR=RUN bash make.sh PHEO1608.E0001ayK04 OUT  one file
    RUN_DIR=RUN bash make.sh PHEO1608 OUT             all files of a package
    RUN_DIR=RUN bash make.sh all OUT                  everything, on all processors (JOBS=n: on n)

Without `RUN_DIR` a working copy is made and thrown away.

## What a file says

A cell is a box in three real parameters with a certified record of one class of solutions (a module `MixTMCert..`). For some cells the search that excludes or closes the class did not end on the whole box. Such a cell is cut into places by halving; a place is named by its path, for instance `2-,1-,2+,0+`: direction and side.

One place is one group of files `PHEO<n>.E<m><letters>`:

* `..D`: the box of the place, the polynomials and radii of its record and the kinds of leaves;
* `..K<nn>`: parts of the search tree. A leaf of the tree carries whole numbers that show why no solution lies there, or that the solution is the known one. The kernel evaluates one test a subtree (`decide +kernel`); numbers from 900 on are tests of the record;
* `..F<nn>`: the same for the trees over the face where the third parameter is 1;
* without a letter behind the place: the record and the closing theorem `ok`. Small places hold everything in this one file, and one file can hold several places.

Files `..j` and `..join` put the places of one cell together. Files `..Jd` and `..Jq<n>` are the parts of a file that would have been too long.

Where a file has the theorem `kill`, it states `RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data b)`, where `b` (`false` or `true`) is the sign of the lift. `RG.RestBoxKillAll B` (module `RG.SpecV2`) says that no end of a curve of solutions has its gauge point in `B`, apart from three kinds of ends that it leaves out: isosceles ends (`CBG1.AnyIso`), ends of the Mono class of cell A (`Rc0cR1.MonoACond`) and ends with equal cubes (`RG.EqCubesAt`). Precisely: every other end with its gauge point in `B` satisfies `GBR9.Red9At`, that is, positive masses and the conditions of case (B) listed there do not hold together. `DQ1bBK.DFR.CellDF D b` is the cell: the points whose block part comes from a zero of the equations in the certified region over a point (ρ2, ρ3, s) of the box of the certificate, with the sign `b`, and whose last number rK (m4/m0 for an end) is s^2 with 0 < s ≤ 1.

## How the files are written

Nearly every number of a file follows from three things: the certificate of the cell, the path of the place, and the shape of the tree. The tables hold these three and little more.

1. **Record of the place.** The program halves the box of the certificate along the path, follows the root with 60 digits from the centre of the cell to the centre of the place, and calculates the centre polynomials in exact whole numbers. The radii of the record are stored. For places with 64-bit seeds the seed is stored as a difference in the last binary places to the exact root and inverse. For 67 certificates the search had a slightly different record of the whole cell; there the differences of its polynomials are stored too (22 files of these cells were written from the certificate itself; `program/cells.py` names them).
2. **Leaves.** For every leaf the table says only which program wrote it (one letter in the tree). The program cuts the polynomials along the path to the leaf and searches the leaf again. There are 13 kinds of leaves and several versions of some programs.
3. **Text.** `data/forms.xz` holds the wording of the files with marks for everything that is calculated.

A file that joins places follows from its tree alone (`program/joins.py`, 2,422 files). 1,124 files stand as texts in `data/texts.xz`: the parts of 25 long files that were cut, and joining files over single cells of a box, about 5 KB each. Of the 5.2 million leaves 1,136 are kept as texts.

## Does it depend on the processor?

The records and the tests in the leaves are whole-number calculations and come out the same everywhere. The searches use floating point to choose, for instance, the pieces of a cover. Two spots would hang on the processor or on the library; both are taken out (`program/portable.py`):

* **Least squares.** Leaves `LfMX` and `LeafD` hold numbers out of a fit. The program does this fit by single steps in a fixed order, which gives the same bits on every machine, and the table holds the small differences to the numbers in the texts.
* **Third powers.** In leaves `LeafEP`, `LeafEQ`, `LeafEV` and `LeafHL` a bisection finds the end points of a cover. It took third powers with numpy's power function, whose last digit differs between processors. Fourteen files in `program/chain` call an exactly rounded third power instead, and the table holds the few steps by which an end point in a text lies beside the calculated one.

910 files, chosen so that every kind of leaf and every program occurs at least three times, were written on four systems: Python 3.14 on a processor with AVX-512; the same with numpy and its linear algebra held to AVX2; the same held to SSE; and a plain Debian 13 (Python 3.13.5, C library 2.41, g++ 14.2). They were the same each time, and also under seven other combinations of the kind of processor and the size of its second cache.

## Tests

The finished folder wrote all 675,132 files, and the SHA-256 of every written file is the one in `NEUTRAL_SUMS.tsv.zst` (Python 3.14.4, numpy 2.5.3, gcc 15.2, AMD processors with AVX-512). 130,167 files were written on an Intel processor as well, in a plain Debian 13 (Python 3.13.5, C library 2.41, g++ 14.2), by a hand that did not make the folder: the same. The checksums also agree with those of the packed texts of the release, which another program had cleaned (675,117 files; the other 15 were held against the list of the release).

## Neutral head

The first comment `/-! .. -/` of every file is stored in the compiled file and names the program that wrote the text, with its folder. Here the folder in front of `pack_hard128_h5_v<number>.py` is left out. In 59 joining files over single cells (packages `PHEO207` to `PHEO212` and `PHEO382`) the words `(GENERATED by ..)` are left out altogether. Nothing else is changed and the number of lines is the same. `NEUTRAL_SUMS.tsv.zst` gives the SHA-256 of every text as it is written here.

## Needs

Python 3 (run with 3.13 and 3.14) with numpy, mpmath, sympy and python-flint; gcc and g++ 14 or newer; an x86-64 processor with AVX2; bash, zstd. No network. `make.sh` reads only this folder (`INPUTS.tsv`: none). Calls of `make.sh` may run side by side with one `RUN_DIR` and one `OUT`.

Time: a single file takes 5 to 10 seconds; all files together took some 400 processor hours. Memory: about 0.4 GB once and 0.1 to 0.2 GB for each process.

Lean options: `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles these.

## Inside

* `make.sh`, `program/make.py`: find the files that are asked for and write them; `program/tables.py` reads the tables
* `program/cells.py`: a line of the table becomes the files of a group; `program/forms.py`: wording, trees and checks; `program/placenum.py`: the numbers of a place and of a leaf; `program/joins.py`: the files that join places
* `program/portable.py`: see above; `program/fastfrac.py`: exact fractions, faster than those of Python; `program/leaf_server.py`: one kind of leaf needs modules of its own and runs as a second process
* `program/chain/`: the search programs as they were used, in 37 folders. Comments were taken out by a program and names of folders made neutral; apart from the third powers the syntax trees of the Python files and the object code of the C files are unchanged. `@ROOT@` stands for the place of the working copy
* `data/certificates.xz`: name, width, degrees, box, root and inverse of the 4,356 certificates; `data/places.xz`: one line a group; `data/texts.xz`: joining files as data, and the files kept as texts; `data/index.tsv`: which packages stand in which block
* `CHECK=1 bash make.sh all OUT` writes nothing and compares every file with `NEUTRAL_SUMS.tsv.zst`; with `LIST=1` it prints the SHA-256 of each
