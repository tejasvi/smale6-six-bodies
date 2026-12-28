# Boxes on an edge, all solutions

This folder writes 8,624 Lean files: all modules whose names begin with `T0Box.` (335 boxes) or `C41T0Box.` (204 boxes), 16 files a box. They belong to input 6; the modules `TTRT0L3.Tile_<tile>` put the boxes of `T0Box` together to 70 tiles, the modules `C41T0Tile.Tile_<tile>` those of `C41T0Box` to 29 further ones. The two packages differ only in their names and in the place of the boxes.

## What the files say

The points of the first kind ("Case 1", points of the problem that are not real) have two real parameters `x` and `y`. These boxes lie on both sides of the edge `t = 0`, where `t = 1/y`; many of them have the edge in their middle or as their side. The last file of a box proves

    theorem box_ok : BoxCovered1 C1Chart.XT c1 c2 r1 r2

that is: **at every point of the first kind with `|x - c1| <= r1` and `|1/y - c2| <= r2` a certain system of linear equations has only the zero solution** (`J7Inj`).

At a pair of parameters the equations lead to 120 solutions, among which every true point stands. For each of them the files hold a tube over the whole box: polynomials of degree 6 in the two parameters and a radius, so that exactly one solution lies in the tube at every point of the box (a test of Krawczyk's kind). Then a quantity that would have to be real, or real and of a certain sign, at a true point has another argument on the whole box, so that the solution is no true point, or the solution is a real one and does not count here. The kernel computes all tests again in whole numbers with 128 binary digits behind the point.

| file | content |
|---|---|
| `BN<name>DataV1` | numbers only: the box, the tubes, the name of the test for each solution |
| `BN<name>BaseV1`, `PairsV1` | tests on the quantities that depend on the parameters only, and that the 120 solutions are different from each other |
| `BN<name>P00V1` .. `P11V1` | the tests for ten solutions each |
| `BN<name>FinalV1` | the theorem `box_ok` |

## How to call it

    bash make.sh T0Box.BN608w32T160h32pFinalV1 OUT     one file; all 16 files of its box are written with it (two to three minutes)
    bash make.sh --all OUT                             all 539 boxes, one process a box: 1.8 GB, some 25 processor hours
    bash make.sh --boxes                               the boxes with their numbers

It needs Python 3.12 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder.

## Where the data come from

There are no data but the names of the boxes (`data/boxes.tsv`): the numbers of a box stand in its name, `BN608w32T160h32p` is `x` from -640/8192 to -576/8192 and `t` from 128/8192 to 192/8192 (`m` at the end: `t` negative). How the tiles were cut into boxes was found by a search that is not needed any more.

For the 120 solutions simple formulas give start values at the centre of the box (`program/t0_families.py`: five families, 36 + 36 + 12 + 12 + 24). Everything else is computed anew: Newton's iteration at the centre and at 81 points of the box, polynomials through these points, the radius, the tests (`program/t0_box.py`, `end_kit.py`). `tk_mirror.py`, `tra1_mirror.py` and `tra2_mirror.py` compute with the same whole numbers as the Lean files. For every solution the first of the degrees 3, 4 and 6 that is enough is taken.

Tests that only say yes or no (that solutions differ) are left to Lean.

## Same bytes

All 8,624 files were written with this folder and compared with the published SHA-256 sums: every one is the same (2026-12-27; a fifth of the boxes under Python 3.13.5, the others under 3.14.4; 26 processor hours in all).

The numbers come from whole numbers and from `mpmath`, which computes in software; the kind of processor and the version of Python do not matter.

## Heads

The first comment of a file names the program that wrote it and, in one short word, its maker. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean --threads=1 -DElab.async=false -o X.olean X.lean

with the imported files on `LEAN_PATH`. Lean reads nothing but the imported files and starts no other program.
