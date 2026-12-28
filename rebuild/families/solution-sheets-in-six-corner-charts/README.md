# Sheets of solutions over boxes of two parameters, in six charts

This folder writes 10,424 Lean files, the modules `C143CKIT.<package>.S<number>` and their parts `.._b<root>_r<path>` (16.7 GB of text). The 40 other modules of `C143CKIT`, which hold the general theorems, stand in the library.

## What the files say

A chart is a system of 6 polynomial equations in 6 complex unknowns with two real parameters that stand for two masses. There are six charts; in chart A, for instance, the parameters are (tau, s) with m3 = s^5 and m2 = 1 - tau s^3, in chart PI they are (u, t) with m3 = 1 - t^5 and m2 = 1 - u t^5.

A sheet is one solution followed over a region of the two parameters. The region is one root box or a row of them, and every root box is halved into four again and again until each box can be certified. Over a box the solution is given by a quadratic polynomial in the two parameters with six radii and an approximate inverse of the matrix of derivatives, all as whole numbers at 2^-60. The kernel evaluates a test on these numbers (`checkSheetTreeG`), and it follows that over every point of the box exactly one solution lies within the radii, and that a certain expression does not vanish there. Along every common edge the tube of one box lies in the tube of its neighbour, so all these solutions are one continuous sheet (`row_ok`). Boxes outside of the region that is asked for carry no tube; the test says so.

| packages | chart | sheets | boxes with a tube | cells of the grid |
|---|---|---|---|---|
| `AWData`, `AXData`, `PatchData` | A | 52 | 80,143 | |
| `HeldData2` .. `HeldData18` | A | 25 | 741,441 | 238,509 |
| `B3Data`, `B3PData`, `B3QData` | B3 | 23 | 156,255 | |
| `B8Data`, `B8XData` | B8 | 26 | 54,670 | |
| `CU4Data` | CU | 9 | 1,545 | |
| `PIkData` | PI | 4 | 228,940 | |
| `W4Data`, `W4FData` | PIs | 4 | 99,231 | |

A part file holds at most 300 boxes; the file on top of a sheet joins the parts. `names/others.xz` lists 18 small files that are stored as they are.

## How to call it

```
bash make.sh C143CKIT.B8Data.S000_b00_r1 OUT       # one file: a second or two
bash make.sh all OUT                               # all files, some five processor hours, as many processes as the machine has processors
python3 program/make_sheets.py check               # makes all texts and compares their SHA-256 with data/new_sums.tsv.xz
```

It needs Python 3 (3.8 or later) without further packages. Nothing is read outside this folder.

## What the program does

`data/sheets.json.xz` (72 KB) holds for every sheet the solution at one point (12 doubles) and the tree of its boxes, one letter for each box. `program/engine.py` follows the solution with Newton's method: from the start to the root box and down the tree to the middle of every box; or, for the sheets over a region with gaps, from cell to cell of a grid, breadth first, and from the middle of a cell to the boxes in it. Over a box it solves at the 9 points of a 3 x 3 grid, fits the quadratic polynomial by least squares, takes the inverse of the matrix of derivatives as a linear function of the two parameters (in the charts CU, PI and PIs as a constant), and rounds everything. `program/charts.py` holds the six systems, `program/exact.py` the exact arithmetic of the checker, `program/texts.py` the words around the numbers.

The radii of a box are 8 times an exact bound of the residual plus 64 (in units of 2^-60). Afterwards some were enlarged until the tubes of neighbours lay in each other; `data/radii.xz` (15 MB) holds what was added, for 612,535 of the 1,362,225 boxes.

## Where the numbers come from

The trees were found by a search: a box for which the test failed was halved in both directions. Some boxes were certified first and halved later, when their enlarged radii failed the test; from there the solution was followed on from the rounded polynomial. The tree marks these 50,281 boxes with another letter. Nothing about the search enters the proof: Lean checks every test again, and a wrong number would be refused.

## Same bytes, and a neutral head line

Every step in double precision stands in the program in the order in which it was done first. Two things that Python would take from the system are written out. Sums: `sum()` adds complex numbers in another way since version 3.14 (four sheets were made in this new way; the data name them). The absolute value of a complex number, by a published formula named in `program/engine.py`: where two candidates for a pivot are equally large, its last digit decides between them, and C libraries differ in it. The four basic operations on complex numbers are those of Python on x86-64 processors; a Python built with fused multiply-add for another kind of processor may give other last digits. `check` and `make.sh` name every text whose sum differs.

All texts were made under two systems, with Python 3.14 and the GNU C library 2.43 and with Python 3.13 and version 2.41 (Debian 13).

In all 10,424 texts the stored head (`/-! Generated by ..`) had named the folder in which the program lay that wrote the file first; this is left out here, with the same number of lines. With the old words in place every one of the 10,424 texts has the published SHA-256 of the Lean text. `data/new_sums.tsv.xz` gives for every module the published sum and the sum of the text as it is written here. Lean keeps this comment, so the compiled files differ from ours in it and in nothing else.

The six systems of equations were turned into programs by sympy 1.14.0; the result stands in `program/charts.py`, sympy is not needed.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1; the options that a file needs stand in the file. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.
