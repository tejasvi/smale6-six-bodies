# Cells of the far part in which solutions meet in pairs, as texts

This folder names 11,545 Lean files of 73 cells, all modules whose names begin with `NPAMC2.V4H.`, `NPAMC2.V4HR.`, `NPAMC2.V4B.` and `NPAMC2.V4BR.`. They belong to inputs 24 to 27; the module `G1NPA.TOP.MAV1` stands above all of them. They are given as finished texts: together 3.5 GB, packed about 0.55 GB.

## What the files say

A cell is a product of three intervals for the parameters `w`, `q`, `t`. The files of one cell prove one statement together, the constant `piece : RGK1.D3G.PieceC (LeadCoreS 1)` in the file `Piece`: **no configuration of the original problem has its parameters in this cell and its distinguished root in the tube of the file `UD`.** Such a configuration would give a solution, with the signs minus and minus, of one of the polynomial systems of the far part. These have at most 120 solutions in all. The files enclose 120 solutions over the whole cell, show that no two tubes hold the same solution, and find in each tube an expression with a sign that it cannot have for a configuration of the original problem. In these 73 cells some of the solutions come so close to each other that no tube can hold one of them alone. Up to twelve such pairs are enclosed by a certificate for both solutions at once.

| file | content |
|---|---|
| `L0`, `L1`, .., `LU` | single solutions: one packed record (a tube) and one test in the kernel for each; the expressions that tie a tube to the one in `UD` |
| `B0`, `B1`, .. | what these tubes mean |
| `WCh`, `WChH`, `WChJ`, `WChJ_ok`, `WE` | the equations for a pair as a program, and that they are the equations of the system |
| `WQ<i>` | certificate for pair number i: polynomials in the parameters and an error bound, one test in the kernel |
| `WT<i>_<j>`, `WR<i>`, `WX<i>` | tubes over pieces of the cell for pair number i, and the statement about both solutions |
| `UD`, `PH`, `PD`, `PX_..`, `Piece` | the tube of the distinguished root, the separation of all tubes, the final statement |

The letters `H` and `B` in the names only say in which round of the work a cell was made; `R` stands for a wider tube around the distinguished root.

## Why texts

The certificates came out of a chain of searches with many trials (cuts of a cell, radii, degrees). Its result is the text itself; the searches are not part of this folder. Lean tests every number, so it does not matter how the numbers were found.

The heads of some files name programs and, in one short word each, their makers. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean reads nothing but these texts and the library while it compiles them. Order: LU, L, UD, PH, B; WCh, WChH, WChJ, WChJ_ok, WE, WQ, WR, WT, WX; PD, PX, Piece (the imports say it).
