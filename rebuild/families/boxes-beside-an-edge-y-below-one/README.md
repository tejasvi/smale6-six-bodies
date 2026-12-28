# Boxes beside an edge, all solutions, y below 1

This folder writes 4,688 Lean files, 1.3 GB, byte for byte: all modules whose names begin with `NPC0XYB.`, 293 boxes with 16 files each. They belong to input 6. The folder `boxes-beside-an-edge-all-solutions` writes the boxes along the same edge for y >= 1 and y < -1 (`C1XBox`).

## What the files say

The points of the first kind ("Case 1", points of the limit equations at m0 = m4 = 4 m5 that are not real) have two real parameters x and y. These boxes lie at the edge x = 0, where a mass goes to nothing, for 0 < y <= 15/16 and -1/2 <= x. The parameters of a box are tau and t with x = -tau^3 and t = 1/y. The last file of a box proves

    theorem box_ok : Case1Pt x y p, 0 < y <= 15/16, -1/2 <= x, tau > 0, tau^3 = -x, (tau, 1/y) in the box  ->  J7Inj p

that is: at every point of the first kind over the box a certain system of linear equations has only the zero solution (`J7Inj`), which the closing files need.

At a pair of parameters the equations lead to 120 solutions, among which every true point stands. For each of them the files hold a tube over the whole box: a polynomial in the two parameters for the unknown z of its family and a radius, so that exactly one solution lies in the tube at every point of the box (a Krawczyk
test). Then, for both signs of the square roots, one of two things is shown: a quantity that would have to be real and of a certain sign at a true point has another argument, so the solution is no true point; or a certified inverse of a scaled five by five matrix shows that the linear equations have only the zero solution there.

| file | content |
|---|---|
| `Box<name>DataV1` | numbers only: the box (`bp` or `bx`), starting values for four quantities that depend on tau and t alone, and for each solution its family, the tube, an approximate inverse of the derivative, starting values for the roots and inverses along the way, powers of t taken out, the names of the tests with what they need, enclosures of four to five quantities |
| `Box<name>BaseV1`, `PairsV1` | tests on the quantities that depend on the parameters alone, and that the 120 solutions are different from each other |
| `Box<name>P00V1` .. `P11V1` | the tests for ten solutions each |
| `Box<name>FinalV1` | the theorem `box_ok` |

| form in `data/boxes.tsv` | boxes | check | tubes |
|---|---|---|---|
| X | 35 | `checkClassJ3X` | degree 6 |
| Y | 168 | `checkClassY` | degree 6 |
| S | 90 | `checkClassS`: the sides of a box in any ratio, some tests after multiplication by a real polynomial that is stored | degree 8 |

## What the program does

For the `Data` file `program/box_data.py` does this:

1. the 120 solutions at the middle of the box from `data/starts.txt.xz` (family, unknown z with 15 digits, values of its steps with 8 digits, in the order of the text); Newton's method with 60 decimal digits makes them exact;
2. each of them is followed over 81 points of the box (121 for degree 8) with step control, and polynomials are fitted; their coefficients are rounded to whole multiples of 2^-128 (`program/follow.py`). In 24 narrow boxes of the form S the last digits of the highest coefficients are rounding errors of these 60 digits, which
   depend on the way by which the solution was once found; there `data/starts.txt.xz` holds the small whole numbers that lead to the digits of the text (2,902 numbers, lines with `!`);
3. the test that Lean makes is made here with the same whole numbers, step for step (`program/kit.py`, `program/edge.py`, `program/tests_one.py`, `program/tests_two.py`); from it come the radius, the inverses, the names of the tests and the enclosures.

The other fifteen files are fixed words with the numbers of the box (`program/texts.py`). No floating-point number of the processor is used, so the texts are the same on every machine. The search that first found the solutions and cut the region into these boxes is not in the folder; nothing depends on it: the file `Pairs` and the
number 120 show that no solution is missing.

## Use

    bash make.sh NPC0XYB.BoxC1E6T1200DataV1 OUT
    bash make.sh check OUT 64

`python3` (tried with 3.9 and 3.13, its syntax is that of 3.8) with `mpmath` (tried with 1.4.1). A `Data` file takes two to five minutes, every other file less than a second; all files took five minutes with 215 processes. The program reads nothing outside this folder.

Result of `check`: texts right 4688, other sum 0.

## Heads

The comment at the head of a file names the program that printed it; this short name has no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program.
