# Far records of input 25, from box and root

This folder writes 55,640 Lean files: the cells `CF..`, `U4bF..`, `V4N..`, `V4S..` and the routes `RRa..` of the package `NPAMMF1`, the cells
`MF..`, `MG..`, `MH..`, `V4R..`, `V4C..`, `V4CR..` and the routes `RRb..` of `NPAMMF2`. They stand below the theorem of the module `G1NPA.TOP.MAV1` (input 25).
55,179 texts are byte for byte the ones that were compiled. In the other 461 one plain comment is shorter by a name (see "What does not repeat").

## What the files say

A point of the chart has masses m1, m2, m3, m5 > 0 with m1 + m2 + m3 = 1 and m2 <= m3, a number t > 0 that is not 1, and two complex numbers u2, u3.
In the corner that is treated here (`MM` in the files: two signs are both -1) three real parameters w, q, t stand for the masses and t, and seven complex
unknowns solve seven equations. u2 belongs to a number U, a root of one polynomial; two of its roots are called far, F+ and F- (`Fp`, `Fm` or `p`, `m` in the names).
For given parameters and given U the solutions form at most 120 classes, where two solutions that differ only in the common sign of three unknowns count as one.

The far region is cut into 6,722 cells. A cell is a box in w, q, t together with one of the two far roots; the first comment of its `Piece` states the box.

* `UD`: the tube of U over the box, and the boxes of the parameters for the ten or eleven kinds of charts that the records use.
* `R0` .. `R4`: 12 to 30 records in a file, by a test of order two: a centre with a slope in each of the three parameters, radii, and an approximate inverse with
  its first derivatives, all as whole numbers over 2^80. For each record the kernel evaluates that for every parameter of the box a solution lies in the stated
  rectangles, that U lies in the tube of `UD`, and that one expression is positive on the rectangles, which cannot be so at a point of the chart.
* `B0`, `B1`, ..: up to 15 records in a file, by a test of order four; here the centre is a polynomial of degree three in the parameters.
* `P0`: only in cells `V4N`: the test for U and the test of the box for records of two close solutions, which stand in other modules (`NPMP1.SP..`).
* `Piece`: the records of the cell joined. `piece` states: no point of the chart has its parameters in the box and its pair (u2, u3) at the value U of the tube.
  120 classes are excluded, and any two of them are different; in some cells a class is covered by several records on parts of the box.
* `RRaM..`, `RRaP..`, `RRbM..`, `RRbP..`: for one leaf of the tree that divides this corner: every point of the leaf whose pair (u2, u3) passes the test of
  the far root F- or F+ belongs to one of the listed cells.

## How to call it

```
bash make.sh NPAMMF2.MGmW40.P409.R3 OUT              # one file, some seconds: OUT/NPAMMF2/MGmW40/P409/R3.lean
python3 program/write.py --all OUT 16                # all files with 16 processes, some tens of gigabytes
python3 program/write.py --check LIST 16             # all in memory against a list: module TAB SHA-256
```

It needs Python 3.10 or later (only its standard library; tried with 3.10 to 3.14), a C compiler for one small file, and the program `zstd` (Python 3.14 can do without it).
`CC` names another compiler, `SERIES_LIB` a library that was compiled before.

## How a record is made

A record encloses one branch z(p) of solutions over a box. Its numbers follow from three things: the seven equations of its chart (`data/charts.json`, 32 charts),
its box, and the 14 double numbers of the root at the middle of the box. `program/series.c` computes from them the slopes, the terms of second and third order (Newton's
method on truncated polynomials), the approximate inverse of the matrix of derivatives, and the derivatives of this inverse (centred differences).
`program/records.py` and `program/forms.py` write the numbers in one of the three forms that occur: packed decimal numbers (`R`), lists with the higher terms as an
expression in p minus the centre (`B` of most cells), lists with the higher terms as tables (`B` of `V4R`).

What a search has chosen cannot be computed so; it is stored: 14 radii a record, for order four also 14 numbers of the test (`ellL`) and the small
differences between the written half-widths of the rectangles and a plain formula.

* `data/records/<block>.xz`: root, radii and the rest for 815,572 records in 130 blocks, in hexadecimal lines; `program/tables.py` says how they lie.
* `data/skeletons/<block>.tar.zst`: the texts with a mark at every number of a record. Files without records are there as they are.
* `data/index.tsv`: block, its first name, number of texts, number of records.

The proof does not use where the numbers come from: the kernel tests each record.

## The last digits

The records were made with numpy on two kinds of processors, with AVX-512 (543,343 records) and with AVX2 only (272,229). The matrix routines of the library numpy uses
round differently on them. `program/series.c` writes out both kinds step by step, with a fused multiplication and addition where the library has one, and a letter in
the tables says which kind a record has. On a processor without this instruction the fused step is worked out exactly (`program/fused_exact.h`). So every processor gives the
same digits, and neither numpy nor a setting is needed.

15,636 records of order two, two thirds of them in cells that reach down to w = 0, have a root with a very small part, which lost its low bits when it was written over 2^80. Some last
digits do not follow from the written root there; the tables hold them (17 numbers for such a record on average).

## What was compared

All 55,640 files were written again by this folder, twice: with the C program compiled for processors with a fused multiply-add, and compiled for older ones, where the fused
steps are worked out in software. No text came out different: 55,179 have the SHA-256 of the list of the Lean sources, 461 the new one of `data/changed_comments.tsv`; with the comment as it was, these have the one of the list too.
A file takes some seconds, nearly all of it for reading its block; all files together took some 76 minutes of processor time.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0.

## What does not repeat

The head of a file names the program that wrote it and its maker, as they were called then. The compiled files store it, so it stays.
In the 461 `Piece` files of the cells `V4N`, `V4C` and `V4CR` a plain comment named the maker of a condition as well. Lean does not store such comments, so the name is
taken out there. `data/changed_comments.tsv` has these modules with the SHA-256 of the text as it was compiled and of the text that this folder writes.
