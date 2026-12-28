# Zeros glued from cells

The files `T<n>HQ`, `HO`, `HN`, `HV`, `HU`, `HA`, `HZ`, `HL`, `HKT` and `T1HX`: 32,947 files, 10.9 GB of text out of 59 MB of tables.

A known zero is held in tubes over many small boxes of masses, the cells; these files join the cells of one zero to one piece. Neighbouring cells are joined by a common mass point at which both hold the same zero.
The name says which zero it is: `T1HQ.Z0607FN...` is the part of zero 0607 in one chart.

* `P<k>`, `Q<k>`, `T<k>`: pieces of the tree of joins (`PieceKK`). A piece is a set of zeros over a union of boxes: over every mass there it holds exactly one point and its copy, and every point of it is excluded by one of two tests in each of the three rotations, for both orders of bodies 2 and 3.
* `W<k>`: for each listed pair of neighbouring boxes a mass point in both boxes and a zero over it that belongs to both pieces.
* `K<k>`: for two lists of boxes (`pairsOK0`, computed by the kernel): every pair of them lies apart, or has no admissible mass in common, or stands in the list of contacts.
* `KR`: the lists of boxes that the files `K` and `T` of a zero share.
* `Z`: the whole piece of the zero.

## The program

`bash make.sh MODULE OUT` writes the text of one file. It needs python3 (3.8 or newer), nothing else, and takes from a tenth of a second to three seconds. It works with whole numbers and fractions only, so nothing depends on the processor or on a library. It reads nothing from outside this folder (`INPUTS.tsv`: none).

What a search over planes that cut no cell found is kept: which pieces are joined in which order, which boxes touch, and which two cells hold the zero at the common point. The numbers follow from this:

* the common mass point of two cells is the middle of the common part of their boxes;
* the test at this point (`incl_of_L`) wants to know where it lies in either box, as three fractions with a common denominator, and all products of these three up to the degree of the cell (84 or 165 numbers each).

`data/<package>.<zero>.xz` has one block a zero (146): the boxes of its cells, then its texts with short signs in the place of all that follows; `program/glue_texts.py` lists these signs at its head and writes the texts out again. Where a point does not lie in the middle, it stands in the block as it is.

All 32,947 files were written again and compared: they are the texts that were compiled, byte for byte.

## What Lean reads while it compiles such a file

Nothing but the imported modules (the cells `BA2RC`, `TMHWC`, `V32H2C` and the kit `BA2R`, `FKB1`, `MWGL`).
