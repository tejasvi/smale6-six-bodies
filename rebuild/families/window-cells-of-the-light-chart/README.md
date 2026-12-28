# Window cells of the light chart

A program that writes 40,585 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the generated files of the package `LCW` and stand below `CoreTopFinalV41` (input 3). The texts together have 11 GB; the tables here have 61 MB.

**It prints, it does not search.** `data/cells/` holds the structure of 96 cells as the search left it: the names of the certificates, the cut trees, which record is used at which leaf, the windows. All numbers of the records are computed anew from the certificates. The search that found the trees is not in this folder.

## What the files prove

A cell is a small box of the masses and of `s`. In this chart a place is given by `p` (complex) and `rho2 / rho3`, and the equations have 120 solutions with names of their own. For every cell `LCW.P4.<cell>` has the theorem `pts`: at every place of the cell one of these holds:

* `a3 = - a2`,
* there are 120 different own solutions (116 on a curve where four are missing),
* the place lies in a window of one of four kinds, and 108, 112 or 116 of the solutions lie outside the region.

`LCW.K4.<cell>` has the theorem `good`: the records that `pts` asks for are good if the certificates of the cell are killed; the kills are proved elsewhere.

The name of a cell is `Q<i>_<j>_<k><letters>` with `m` for minus; the letters tell versions of the same cell apart. Two cells (`Qm69_1_31wb`, `Qm70_1_31wb`) are cut into two halves `h1`, `h2` of the rectangle in which the root `a2` lies.

## The files of a cell

* `D4`: the records of the 120 solutions. A record belongs to one certificate of the package `GCPL` (one solution, or a pair of solutions that come close, over one box of places) and holds its box and rectangles for the numbers that are compared later.
* `B4`: constants, the leaves of the cut tree (box, and for each of the 120 solutions the number of the record that is used there), the numbers of the window leaves, the boxes of the upper nodes.
* `V4`, `T4`: the cut tree. The kernel computes that every leaf holds its part of the start box and that every other end is empty, by one of seven tests.
* `S4`: for 40 to 160 leaves the kernel computes that their records belong to different own solutions, or that the leaf lies in a window and enough of its records lie outside the region.
* `K5`, `K4`: the records fit their certificates (computed by the kernel).
* `P4`: the theorem of the cell.

## How to write a file again

    bash make.sh LCW.S4.Qm10_10_31w_0 OUT
    bash make.sh needs LCW.D4.Qm31_6_31wf_1

THE TEXTS OF THE CERTIFICATES HAVE TO STAND THERE FIRST for the kinds D4, S4 and for the files K5 that hold pairs of solutions: `OUT/GCPL/<name>.lean`. The program reads the numbers `c<k>_pc`, `c<k>_h`, `c<k>_B` out of them. The folder `certified-discs-light-chart` of this release writes these texts; `names/certificate_modules.txt.zst` has the names of all 127,619, and `names/inputs.tsv.zst` has one line for each of the 26,273 files that need certificates, with their names, and `make.sh needs MODULE` names those that one file needs. The other kinds need nothing.

* `program/make.py`: which cell, which files. `program/tables.py`: the form of the tables (xz, from Python's own library).
* `program/whole_numbers.py`: from a certificate to its record, and the constants of a cell; whole numbers only.
* `program/texts.py`: the text of every kind of file. The cells were written by six editions of one generator; where they differ, the table names the edition.
* `program/groups.py`: for the files S4 of the later editions: the records of a part are sorted by a tree of thresholds, so that only few pairs are compared.

## What repeats

Every one of the 40,585 files was written once by this folder as it lies here, under Python 3.13.5 (Debian 13), out of the texts of the certificates, and its SHA-256 is the one in the list of the Lean sources. 16 cells of all forms (7,512 files) were written a second time under Python 3.14.4, with the same result.

Everything is whole numbers but one step: `program/groups.py` compares counts by their power 1.25 and sorts numbers after they were rounded to floating point.

Needs Python 3.11 or later, nothing else. All 40,585 files take about one hour of one processor, the largest cell 1 GB of memory.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of each file names the generator and its makers. The heads are left as they are; for this reason these names stand in one line of `program/texts.py`.

## The other files of the package

The library files of `LCW` (`CellV1`, `MixV2`, `FastV5` and others) are written by hand and stand with the library; thirteen more, eight of them on strips beside collapse tubes, stand in the folder `kit-files-of-the-window-cells-as-texts`.
