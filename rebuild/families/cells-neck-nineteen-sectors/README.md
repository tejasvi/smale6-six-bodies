# Cells of the neck, one chart in nineteen sectors

These are texts, not a program: 367,959 Lean files, 26 GB plain and 724 MB packed (2 KB a file), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `CR1NECK.FinalUNV2` and `X5PinNFA.R4.Tip`, two closing files of input 25.

## What a cell is

A cell is a box in three real parameters, `P 0` = lam, `P 1` = d and `P 2` = v, in one of nineteen sectors (their constants are `cS`). The name gives the box: in `C09K6L72_80D12_16Vm64_64Pl0v1` the sector is 9, lam goes from 72/64 to 80/64, d from 12/64 to 16/64, v from -64/64 (`m` = minus) to 64/64, and every letter behind `P` halves one of the three, 0 for the lower and 1 for the upper half, here first lam, then v. A box with `W` or `R` in its name has other bounds, `t` numbers its tiles, and `_lcut` marks a box that ends earlier in lam. The exact box of every cell stands in its file `..V6`: centres `CSc` and half widths `HSc`, integers over 2^96. There are 17,634 cells, and each has its three files `..V6`, `..CellV1` and `RouteQ...LeafV4`.

## What a file says

For every parameter of a cell the files account for 120 solutions of the equations of this chart. 90 of them are given by certified records from other files, and `..V6` collects these: a key for each record (17 discs in the complex plane that contain 17 quantities of its solution) and, for each pair of records, the place in the two keys where the discs are disjoint. The other 30 shrink to the origin of the chart as d goes to 0. They are covered by leaves in rescaled coordinates, on two regions: `U` files where lam^15 <= kap^5 d, `L` files where lam^15 >= kap^5 d (`Uw1`, `Uw2`, .. are windows of kap).

Each region has the same steps: the leaves with their keys; lists of all leaves in groups; for each class of solutions a binary tree of boxes that shows that its leaves cover the whole region; for each group the certificates that tell it from all later groups. The rows and trees are evaluated by the kernel (`decide +kernel`). `pieceU` and `pieceL` put a region together, `pieceCell` the cell, and `own_cell` says that every solution over the box, with its pair u2, u3 in the tube of the cell, belongs to the piece.

`LeafV4` states the cell in the form in which the parts above read it: four groups of solutions, one of them from this chart. What the other groups need are hypotheses (`Inputs`) of its last theorem; other files prove them.

## Where the numbers come from

They were searched, not derived, by programs in exact integer arithmetic. The program takes the records that meet the box, computes the keys, looks for each pair of groups for a component of the keys with disjoint discs, and builds the trees by halving. Where a pair stays open or a tree does not close, finer boxes are tried, and then the cell itself is cut into two halves; the letters behind `P` are the trace of this. The records (centres as polynomials, radii) stand in the families that these files import: `FRS1CellU` (the tube of a cell), `FRS1P`, `U54L`, `U54P`, `PKU`, `WGLU1` and `QG1BPair` (the 90 records), `PKU5` and `FRS1C5P` (the leaves at the origin), `FRS1CellH4G` (guarded records). Every other file of the family that they import is in `texts.list` or in the library.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled one file at a time with `--threads=1 --tstack=1048576`; many files set `Elab.async` to false themselves. Nothing but the imports is read while a file compiles.

## What does not repeat to the byte

Not tested for this folder. Six general files name a note or a file in a stored comment (`FRS1Cell.C5CovSplitV1`, `C5CovSplitV2`, `C5PairLeafV1`, `C5PairPieceV1`, `C5PairPieceV2`, `C5PieceWZV4`). If that comment is made neutral, their compiled files change; all statements and proofs stay.
