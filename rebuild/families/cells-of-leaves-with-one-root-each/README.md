# Cells of leaves with one root each (kinds L77RP.<cell>.<cell>M<k>, Fams, Cell, Hleaf, HleafT)

A program with its tables. It writes 5,391 Lean files, 38 GB, byte for byte; the tables take 9.3 MB.

## What the files say

A cell is a box in three parameters. Over it stand up to some hundred trees, one for each root box of an equation in one complex unknown; a tree cuts the
cell into small boxes, the leaves.

* `<cell>Fams` (381): the families of the cell. A family is a straight-line program (sums, products, inverses, square roots with a chosen sign) for the unknown
  and what is computed from it, with four sign conditions. `FamsOk`: the families have the right form.
* `<cell>M<k>` (3,867): up to some thousand leaves each. A leaf is its path in the tree, its small box and one or more root boxes; its record holds the number of a family, a quadratic model
  of the root over the small box, an error radius and an approximate inverse of the derivative. `K<j>`: the kernel computes the test of one leaf
  (`l77rLeafChkB`: the parameters of the box lie in the intervals of the record, the equation has a root within the radius of the model, by a Krawczyk test, the root lies in the root box, and the sign
  conditions hold). `Chunk<i>`: the same for a block of leaves as one list.
* `<cell>Cell` (381): the trees of the cell and that they fit: every tree is made of its leaves and of parts that are treated elsewhere (`okB`), it lies over the cell, and any two trees keep apart.
* `<cell>Hleaf`, `<cell>HleafT` (762): what the leaves give together, with the summary of the cell (`CellSum`), for the cell and for its second form.

They belong to a part of the proof beside the 39 inputs.

## What the program does

`data/cells.txt.xz` keeps for each of the 3,661,182 leaves only the path, the number of the family and, rarely, a start value and a correction, some two bytes a leaf after packing. All else in the files `M<k>` is
computed (`program/tables.py`, `program/leaves.py`, `program/records.cpp`):

1. the box of the leaf from the box of the cell and the path; the three intervals from the box, by whole-number bounds for the exponential function (`program/exp_table.txt`);
2. the root on a grid of 125 points of the small box by Newton's method, the least-squares quadratic through 27 of them, four times its largest miss on the 125 points as the radius, the inverse of the derivative as a quotient of differences;
   the numbers are rounded to whole multiples of 2^-32;
3. the root boxes, and in the second form of the files (250 cells) the hints, that is every inverse and square root of the test as a quadratic model with error: the same whole-number arithmetic that the kernel carries out;
4. the packing of all this into long numbers, and the text.

Step 2 uses plain double operations in a fixed order; the corrections in the table (`i:d`) put right the last places of the approximate inverse, where the original search had other rounding. So the
texts do not depend on the machine. The other four files of a cell stand in `data/texts.txt.xz` as they are; `data/sums.tsv.xz` has the SHA-256 of every text.

The search that cut the cells into these leaves is not in the folder. Nothing depends on it: Lean checks every leaf, and `Cell` says that nothing is missing.

## Use

    bash make.sh L77RP.C2488pm.C2488pmM0 OUT
    bash make.sh check OUT 48

`python3` (tried with 3.9 and 3.13, its syntax is that of 3.8; nothing beside its own library) and `g++`. The C++ program is compiled at the first call with `-O2 -std=c++17 -ffp-contract=off`. One file takes two to three seconds, most of it for reading the tables;
all 38 GB took 87 minutes of processor time, 100 seconds with 60 lanes. The program reads nothing outside this folder.

Result of `check`: texts right 5391, other sum 0.

## Steps taken from other programs

`program/hypot_from_glibc.h` follows the GNU C Library (LGPL-2.1-or-later, notice in the file); the complex division, power and square root in `program/records.cpp` follow CPython (PSF-2.0). The original search used these
functions, and their last digits stand in the texts.

## Heads

The comments at the head of the files name the programs that printed them; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program. The files set `Elab.async` to false themselves.
