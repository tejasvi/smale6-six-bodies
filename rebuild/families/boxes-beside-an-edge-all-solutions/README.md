# Boxes beside an edge, all solutions

This folder writes 18,144 Lean files: all modules whose names begin with `C1XBox.`, 1,134 boxes with 16 files each. They belong to input 6; the 42 modules `C1XTile.T_<tile>V1` put the boxes together to tiles.

## What the files say

The points of the first kind ("Case 1", points of the problem that are not real) have two real parameters `x` and `y`. These boxes lie at the edge `x = 0`, some of them (names `D..`) at the corner where also `1/y` goes to 0. The parameters of a box are `tau` and `t` with `x = -tau^3` and `t = 1/y`; `tau` may come down to 0. The last file of a box proves

    theorem box_ok : Case1Pt x y p, tau > 0, tau^3 = -x, (tau, 1/y) in the box  ->  J7Inj p

that is: **at every point of the first kind over the box a certain system of linear equations has only the zero solution** (`J7Inj`).

At a pair of parameters the equations lead to 120 solutions, among which every true point stands. For each of them the files hold a tube over the whole box: polynomials of degree 6 in the two parameters and a radius, so that exactly one solution lies in the tube at every point of the box (a test of Krawczyk's kind). Then either a quantity that would have to be real and of a certain sign at a true point has another argument, so that the solution is no true point, or a certified inverse of a scaled 5 x 5 matrix shows that the linear system has only the zero solution there. The kernel computes all tests again in whole numbers with 128 binary digits behind the point.

| file | content |
|---|---|
| `Box<name>DataV1` | numbers only: the box, the tubes, the inverses |
| `Box<name>BaseV1`, `PairsV1` | tests on the quantities that depend on the parameters only, and that the 120 solutions are different from each other |
| `Box<name>P00V1` .. `P11V1` | the tests for ten solutions each |
| `Box<name>FinalV1` | the theorem `box_ok` |

## How to call it

    bash make.sh C1XBox.BoxPT1H2FinalV1 OUT     one file; all 16 files of its box are written with it (two to four minutes)
    bash make.sh --all OUT                      all 1,134 boxes, one process a box: 5.3 GB, some 55 processor hours
    bash make.sh --boxes                        the boxes with their numbers

It needs Python 3.12 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder.

## Where the data come from

`data/boxes.tsv` has the four numbers of each box and the stage of the theorem file that it uses. `data/starts.txt.xz` has, for the 788 boxes at the edge, rough values of the 120 solutions at the centre with six digits, in the order in which they stand in the files. They were read out of the texts: the order comes from the way in which our search went from box to box, and nothing else is needed from that search. For the boxes at the corner simple formulas give the start values. Everything else is computed anew: Newton's iteration at the centre and at 81 points of the box, polynomials through these points, the radius, the tests, the inverses (`program/certificates.py`, `edge_kit.py`, `corner_kit.py`, `end_kit.py`). `tk_mirror.py`, `tra1_mirror.py` and `tra2_mirror.py` compute with the same whole numbers as the Lean files; `texts.py` writes the files.

Tests that only say yes or no (that solutions differ, that other branches are no solutions) are left to Lean.

## Same bytes

All 18,144 files were written with this folder and compared with the published SHA-256 sums: every one is the same (2026-12-27; half of the boxes under Python 3.13.5, half under 3.14.4; 53 processor hours in all).

The numbers come from whole numbers and from `mpmath`, which computes in software; the kind of processor and the version of Python do not matter.

## Heads

The first comment of a file names the program that wrote it and, in one short word, its maker. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean --threads=1 -DElab.async=false -o X.olean X.lean

with the imported files on `LEAN_PATH`. Lean reads nothing but the imported files and starts no other program.
