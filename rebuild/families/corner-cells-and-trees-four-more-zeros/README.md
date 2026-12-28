# Corner cells and trees of four more zeros, input 33

This folder writes 5,848 Lean files, the modules `LWZ.Z1266..`, `LWZ.Z1295..`, `LWZ.Z1324..` and `LWZ.Z1331..`. They are used in input 33, below the theorem `D3ASM1.LastThmR23`. The other files of the package `LWZ` stand in another folder.

## What the files say

Near a corner of the space of masses the masses are given by three small parameters (a chart), and the unknowns are ten complex numbers. A cell is a box of the three parameters with a polynomial for every unknown, an approximate inverse of the Jacobian and radii, all as whole numbers.

| kind | files | content |
|---|---|---|
| cells | 4,515 | cells of one root box of a zero in a chart near a corner of the masses: the numbers of every cell, the row test (exactly one zero within the radii over the whole cell, `ok`) and the exclusion criterion T1P at that zero (`kill`) |
| trees | 1,333 | the tree of the cells over one box of parameters, with the test of every wall between two cells: exactly one zero over every mass of the box in the region of the chart (`piece`), and T1P at it (`kill`) |

`T1P` is one of the exclusion criteria of the library, a condition on a solution, defined in the module `GBC127A1.KillLeafZV1`. In the name of a module the number after `Z` is the zero, the letters before `r` are the chart (and a part of its boxes), the number after `r` is the root box; `c<k>` are its cells, `s<k>`, `b<k>` and `h<k>s<k>` smaller boxes inside it.

## How to call it

```
bash make.sh LWZ.Z1331s_2Kr6c0 OUT     # one file
bash make.sh all OUT 8                  # all files, 8 at a time
```

It needs Python 3.8 or later without further packages, and a C++ compiler: `make.sh` compiles the one file `program/cell_numbers.cpp` at the first call (or takes the program named in the variable `CELL_NUMBERS`). Nothing is read outside this folder. All files together are 2.6 GB of text and take about 1 processor hours.

## What the program does

The texts of one kind differ only in names and numbers. `data/texts` holds the templates and, for every file, its row in a table: a word, a number, or a whole list of numbers (a tree). `program/write_texts.py` puts the row into the template; its head explains the format. There are 1,570 templates and 1.5 MB of tables.

The long lists of numbers of the 25,350 cells stand in the template only as a mark, and `data/cells` holds what is needed to print them: the box, the value of the solution in the middle of the box, and the radii, as they are; for the other numbers only a small difference. Those numbers are the coefficients of a polynomial of degree 6 or 8 in the three parameters for every unknown, and of a polynomial of degree 3 or 5 for every entry of an approximate inverse of the Jacobian. `program/cell_numbers.cpp` computes them from the box and the middle value: it finds the solution in 9 x 9 x 9 (or 11 x 11 x 11) points of the box by Newton steps and takes the polynomial that lies nearest to the values (least squares), with plain double operations in a fixed order, so that every machine gives the same result. The numbers in the texts were computed once in the same way with a linear algebra library whose last digits depend on the processor; what differs in the last places is stored. In most cells the inverse stands with coefficients of 24 binary places; there nearly all differences are zero. `program/cells.py` explains the format of the tables, `program/cell_text.py` prints the lists as they stand in the texts (a polynomial is one long whole number).

## Where the numbers come from

They were searched, not derived. Programs cut the boxes until the test of every cell held, and looked for a tree over every root box whose walls between two cells all pass; where no point of a wall passed, a tiny cell was put on it (a bridge). Nothing about these searches enters the proof: Lean checks every test again, and a wrong number would be refused. The searches are not needed to write the texts and are not part of this folder.

## Same bytes

All 5,848 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: all are the same. The heads of the files name the programs that wrote them first and their makers (`emit_lw_v3.py`, `emit_c44_v9.py` and similar). These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
