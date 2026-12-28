# Cells and pieces with one heavy mass, input 33

This folder writes 320,808 Lean files, the modules whose names begin with `T9PH1`, without those whose second part begins with `H` (they are not in this folder) and without 530 that stand in the library. They are used in input 33, below the theorem `D3ASM1.LastThmR23`.

## What the files say

At the edge of the space of masses, where one mass is much larger than the other two, some solutions of the equations run towards a collision or towards infinity. There the equations are written in charts in which these solutions stay finite. A chart has three parameters and ten or eleven complex unknowns; its equations stand in the module `T9PH1.<chart>.Chart` as a list of single steps (a sum, a product, a constant). A cell is a small box of the three parameters together with one certified solution over the whole box.

| kind | files | content |
|---|---|---|
| cell | 47,833 | the numbers of one certified cell: over a box of three parameters of a chart a centre polynomial for each unknown, an approximate inverse of the Jacobian and the radii of a box around the centre |
| test | 143,499 | one cell: the kernel test of its numbers and the theorem that the chart equations have exactly one solution in the box around the centre, for every parameter of the cell |
| tube | 47,833 | one cell as a finite piece: finitely many solutions over every mass of its closed set of masses (predicate PieceF) |
| cells | 20,408 | up to sixteen cells in one file: numbers, kernel tests, the finite piece of each cell, and for most of them that every solution in it over the masses with 1 <= m1 <= m2 and 512 m2 <= m3 meets the exclusion criterion T1P of the library |
| kill | 4,320 | every solution in these cells, or in a whole piece, over the masses with 1 <= m1 <= m2 and 512 m2 <= m3 meets the exclusion criterion T1P of the library; up to sixteen cells of other files in one file |
| touch | 47,259 | touching cells of a piece carry the same solution: a list of pairs, for every pair one rational point of both boxes and the test that each solution lies in the box of the other; one evaluation for up to some hundred pairs |
| table | 513 | the cells of one piece as a table, numbered in the order of the tree of boxes |
| piece | 8,941 | all cells of one zero in one chart together as one finite piece (predicate PieceF) over the masses of its root box, the cover of these masses by a tree of boxes, and what follows for the whole piece |
| join | 147 | pieces of two charts, or of two parts of a zero, as one piece: they agree over their common masses |
| frame | 55 | charts, frames and general theorems: the equations of a chart as a program, the masses as functions of the parameters, what a cell, a contact, a kill and a cover have to prove; written once for each chart |

`PieceF T M` says: over every mass of the closed set `M` the set `T` holds finitely many solutions, and they stay bounded near every mass of `M`. `T1P` is one of the exclusion criteria of the library, a condition on a solution, defined in the module `GBC127A1.KillLeafZV1`; the theorems `killH` state it for every solution in a cell over the masses with `1 <= m1 <= m2` and `512 m2 <= m3`. The definitions stand in the library.

## How to call it

```
bash make.sh T9PH1.E12C2.O0006E001 OUT     # one file
bash make.sh all OUT 16                     # all files, 16 at a time
```

It needs Python 3.8 or later without further packages, and a C++ compiler: `make.sh` compiles the one file `program/cell_numbers.cpp` at the first call (or takes the program named in the variable `CELL_NUMBERS`). Nothing is read outside this folder. All files together are 102 GB of text and take about 10 processor hours.

## What the program does

The texts of one kind differ only in names and numbers. `data/texts` holds the templates and, for every file, its row in a table: a word, a number, or a whole list of numbers (the points, the pairs, the tree). `program/write_texts.py` puts the row into the template; its head explains the format. There are 37,100 templates and 162 MB of tables.

The long lists of numbers of the 365,095 cells stand in the template only as a mark, and `data/cells` holds what is needed to print them: the box, the value of the solution in the middle of the box, and the radii, as they are; for the other 3,333 million numbers only a small difference. Those numbers are the coefficients of a polynomial of degree 6 in the three parameters for every unknown, and of a polynomial of degree 4 for every entry of an approximate inverse of the Jacobian. `program/cell_numbers.cpp` computes them from the box and the middle value: it finds the solution in 9 x 9 x 9 points of the box by Newton steps and takes the polynomial that lies nearest to the values (least squares), with plain double operations in a fixed order, so that every machine gives the same result. The numbers in the texts were computed once in the same way with a linear algebra library whose last digits depend on the processor; what differs in the last places is stored. `program/cells.py` explains the format of the tables, `program/cell_text.py` prints the lists as they stand in the texts (a polynomial is one long whole number, 96 binary places a coefficient).

## Where the numbers come from

They were searched, not derived. A program cut the boxes of the parameters until the test of the cell held, looked for a common point of two cells that touch, and wrote the text only when every test in whole or rational numbers held. Nothing about these searches enters the proof: Lean checks every test again, and a wrong number would be refused. The searches are not needed to write the texts and are not part of this folder.

## Same bytes, and a neutral head

All 320,808 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: 319,972 are the same. In the other 836 files a few words of a comment were taken out, with the same number of lines (a remark on the work stood there); everything else is unchanged. `data/new_sums.tsv` gives for each of them the name, the SHA-256 of the published text and the SHA-256 of the text as it is written here. Lean keeps such a comment inside the compiled file, so the compiled file of these modules does not have the published sum; its theorems and proofs are the same. The map says "stored head changed" for them.

The heads of the files name the programs that wrote them first and their makers (`emit_lean1_v2.py`, `fk_grp_v10.py`, `packgroup_v6.py` and similar). These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
