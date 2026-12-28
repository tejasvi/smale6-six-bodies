# Boxes beside an edge, two bodies exchanged

This folder writes 3,760 Lean files: all modules whose names begin with `TTRMirB.`, 235 boxes with 16 files each. They belong to input 6; the 17 modules `TTRMirT.T_<tile>V1` and `TTRMirT.R_<rectangle>V1` put the boxes together.

## What the files say

The points of the first kind ("Case 1", points of the problem that are not real) have two real parameters `x` and `y`. These boxes lie at the edge `y = 0` with `x < 0`; an exchange of the bodies 2 and 3 carries the edge `x = 0` over to it, so that the same equations serve as in `boxes-beside-an-edge-all-solutions`, now with negative parameters. The parameters of a box are `tau < 0` and `t < 0` with `y = -tau^3` and `x = 1/t`; `tau` may come up to 0. The last file of a box proves

    theorem box_ok : Case1Pt x y p, y > 0, tau < 0, tau^3 = -y, (tau, 1/x) in the box  ->  J7Inj p

that is: **at every point of the first kind over the box a certain system of linear equations has only the zero solution** (`J7Inj`).

At a pair of parameters the equations lead to 120 solutions, among which every true point stands. For each of them the files hold a tube over the whole box: polynomials of degree 8 in the two parameters and a radius, so that exactly one solution lies in the tube at every point of the box (a test of Krawczyk's kind). Then one of these holds on the whole box: a quantity that would have to be real and of a certain sign at a true point has another argument, so that the solution is no true point (for some solutions only after a multiplication by a real polynomial that stands in the file); or the solution is a real one and does not count here; or, in ten boxes, a certified inverse of a scaled 5 x 5 matrix shows that the linear system has only the zero solution there. The kernel computes all tests again in whole numbers with 128 binary digits behind the point, in 36 boxes with 192.

| file | content |
|---|---|
| `Box<name>DataV1` | numbers only: the box, the tubes, the polynomials and inverses for the tests |
| `Box<name>BaseV1`, `PairsV1` | tests on the quantities that depend on the parameters only, and that the 120 solutions are different from each other |
| `Box<name>P00V1` .. `P11V1` | the tests for ten solutions each |
| `Box<name>FinalV1` | the theorem `box_ok` |

## How to call it

    bash make.sh TTRMirB.BoxN816H816T4736W128FinalV1 OUT     one file; all 16 files of its box are written with it (three to six minutes)
    bash make.sh --all OUT                                   all 235 boxes, one process a box: 1.3 GB, some 16 processor hours
    bash make.sh --boxes                                     the boxes with their numbers

It needs Python 3.12 or later with the package `mpmath` 1.3.0 (`pip install mpmath==1.3.0`), nothing else, and it reads nothing outside this folder.

## Where the data come from

The numbers of a box stand in its name: `N816H816T4736W128` is `tau = -816/8192 +- 816/8192`, `t = -4736/4096 +- 128/4096`; with `V` in front `t` counts in units of 1/65536. `data/starts.txt.xz` has for each box rough values of the 120 solutions at the centre with six digits (ten where two lie near to each other), in the order in which they stand in the files, and the set of equations that is used for each. They were read out of the texts: the order comes from the way in which our search went from box to box, and nothing else is needed from that search. Everything else is computed anew: Newton's iteration at the centre and at 81 points of the box, polynomials through these points, the radius, the tests, the inverses (`program/certificates.py`, `edge_kit.py`, `end_kit.py`). `tk_mirror.py`, `tra1_mirror.py` and `tra2_mirror.py` compute with the same whole numbers as the Lean files; `texts.py` writes the files.

In 15 boxes, where two solutions nearly meet, the last digits of some coefficients depended on the rounding on the way from box to box. `data/last_digits.tsv` has these differences: 1,315 coefficients of 180 solutions, at most 1,049 units of the last of the 128 binary digits. They are added before the radius and the tests are computed.

Tests that only say yes or no (that solutions differ) are left to Lean.

## Same bytes

All 3,760 files were written with this folder and compared with the published SHA-256 sums: every one is the same (2026-12-27; a fifth of the boxes under Python 3.13.5, the others under 3.14.4; 16 processor hours in all).

The numbers come from whole numbers and from `mpmath`, which computes in software; the kind of processor and the version of Python do not matter.

## Heads

The first comment of a file names the program that wrote it and, in one short word, its maker. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean --threads=1 -DElab.async=false -o X.olean X.lean

with the imported files on `LEAN_PATH`. Lean reads nothing but the imported files and starts no other program.
