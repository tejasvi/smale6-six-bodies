# Split trees on rectangles for four bodies in a kite, two of them close to each other

6,221 Lean files `HAL1L1.*`, 6.1 GB as texts. The program writes every one of them again byte for byte out of half a megabyte of tables.

## What the files say

A kite (`KiteSol` in `HpureVirialExterior_v1`) is a solution of Dziobek's equations for four bodies in complex form: two bodies of mass 1 stand at the points i and -i, the other two, with masses M2 and M3, at the real points x2 and x3 with complex partners W2 and W3; y is the multiplier of the equations. The files treat the strip 2^-12 <= x3 <= 2^-7 with 0 <= x3 - x2 < x3, where the third and the fourth body come close to each other.

* `HAL1L1.C14.<cell>` (1,520 files), theorem `cellOK`: for every kite in scope (`InScope`: 0 < x2 < x3, both masses positive, M3 (x3 - x2) < 2 x2) with 2^-k <= x3 <= 2^(1-k), |W2| <= 8, |W3| <= 8, |y - 1| <= 1/2, W2 and W3 more than 1/2 away from i and -i, with given signs of four square roots, and with W2 (cells `W2_..`) in one rectangle and outside small discs round 0 and the two square roots of 3 (cells `W3_..`: W3 there, and W2 in one of the discs), one of the conditions `LagCore` (W2 or W3 near a special point, or W2 and W3 close to each other and one of them not small) gives |W2| < 1/4 and |W3| < 1/4.
* `HAL1L1.C14.<cell>_P<number>` (3,464 files): the split trees. A cell is cut into tiles, boxes of x3 and x3 - x2; for each tile the rectangle of W is cut until at every point of every small rectangle one of the tests of the template holds. A leaf is one whole number that packs the witnesses of its test; the theorems `c0`, `c1`, .. say that `checkTreeP` accepts it, evaluated by the kernel (`decide +kernel`).
* `HAL1L1.C14.<cell>_D` (1,149 files): the constants of the tiles of a cell.
* `HAL1L1.T14.*` and `HAL1L1.T15m.*` (68 files): the templates. Each one holds the program `P0`, a list of simple steps for one choice of the signs, its tests, and the proof of what the tests mean for a kite.
* `HAL1L1.CV14.*` (20 files): the cells of one rectangle put together, then the rectangles, which cover the upper half of the disc |W| <= 8; the lower half follows by conjugation.

All of it ends in `HAL1L1.FinalLagDiagV1` (input 35), which stands in the library with the other hand-written files of the package.

## How the texts are made

`data/cells.txt.xz` has one line for each cell: its name, the form of its files (1 or 3), how many leaves a file may hold, the template, the cuts of the cell into tiles, the split tree of every tile, and a list of places (see below). In a tree 1 is a leaf and 0 a cut; every cut goes through the middle, along the side that is longer in proportion to the whole rectangle, so nothing else has to be stored: 2,651,478 leaves of 8,791 tiles.

`program/numbers_of_leaves.py` reads the program `P0` out of the text of the template and evaluates it on the rectangle of a leaf with affine forms in whole numbers (units of 2^-60). The witnesses, the first test that holds, and the number of steps that could be done follow from the rectangle alone. `program/write_text.py` packs them and writes the texts.

One place uses floating point. The inverse square root of a complex number begins with a value in double precision, and the two slopes of its form keep the last digits of that value. The search took the modulus from a C library that rounds it the wrong way now and then. Here the modulus is rounded correctly by whole-number arithmetic, and the 290,343 places where the library gave the neighbouring double are stored (`tile/leaf/root` and a sign: + for the next larger double, - for the next smaller one). So the program gives the same bytes on every machine, whatever its processor and its C library.

The templates and the covers, 88 files, are not computed; they stand in `data/kept.txt.xz` as they are.

    bash make.sh MODULE OUT                               one file
    python3 -I -B program/write_text.py --all OUT LANES   all files
    python3 -I -B program/write_text.py --sums LANES      only the SHA-256 of every text
    python3 -I -B program/write_text.py --list            the names

## Does the same text come out?

Yes. All 6,221 texts were written by this folder and compared with ours by SHA-256: every one is the same byte for byte. This run was made with the Python of a plain Debian 13 (3.13.5).

The heads of the texts name the program and the maker that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Where the trees come from

They are what the rule gives: a rectangle was cut whenever no test held on it, and a tile was cut in halves (along x3 or x3 - x2, whichever side was longer) whenever its tree became too deep or too large. The shapes were read out of the texts.

## Versions and time

Python 3.9 or later with its standard library, nothing else, no compiler. One leaf takes about a thousandth of a second, all files together take one processor hour. Lean 4.35.0, Mathlib at commit 56a005855ea1. `Elab.async` is switched off in the files themselves. They read nothing but their imports and start no program.
