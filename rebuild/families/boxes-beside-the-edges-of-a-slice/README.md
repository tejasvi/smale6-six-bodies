# Boxes without a solution beside the edges of a slice

This folder writes 9,243 Lean files, all modules with names `BT5_<chart>_<set>_m<number>` and `BT6_<chart>_<set>_m<number>`: 15.9 GB of text out of 72 MB of data. They stand below the theorem of the module `CaseIpB2SliceFinalTop_v14`. The six files `BT.._<chart>_<set>_top` that put the modules of a set together are short; their texts go out as they are (`texts.list`).

## What the files say

The equations of the slice have two real parameters and two complex unknowns `P` and `Q`. Near the edges of the range of the parameters the coordinates are blown up; every edge has a chart of its own (`BCplxS0`, `BRhiIu0`, `BRmidS0`, ...), with two real coordinates `x`, `y` (in Lean `A1`, `sg`; the edge is `y = 0`) and the complex coordinate `P`. The third power `Q3` of `Q` is a function of `x`, `y` and `P`.

A theorem of these files is `BoxClosed_<chart> a b c d e f g h`: whole numbers at the scale 2^40 that give a box, `x` in [a, b], `y` in [c, d], Re `P` in [e, f], Im `P` in [g, h]. It says that there is a tree that the check function of the chart accepts over this box. The library concludes from it (theorem `boxClosed_<chart>_sound` of the chart) that **at no point of the closed box with y > 0 the equations of the chart (`KSys_<chart>`) have a solution**, apart from the places that this theorem leaves to other files:

* `P` outside the disc |P| <= 17/16 (|P| <= 5 in the chart `BCplxS0I`), and in `BCplxS0O` the points with |y / P| > 1/2;
* in the charts `BRmid..` and `BRnhi..` the points at which |Q| is below a bound of the chart and `P` lies within 1/2 of 1 or of the cube root of unity (-1 + i sqrt(3)) / 2. In four of them (`BRmidA1w`, `BRmidS0e`, `BRmidS0x`, `BRnhiS1e`) also the points with `P` within 1/4 of -1 or of 0, in the last three for x >= 7/8 only; and in `BRmidA1w` those with `P` within 1/4 of 1 for 1/16 <= x <= 15/16 and y >= 13/32.

The trees of this folder have 169,382,574 ends together. A tree cuts the box in halves. On a part of it Q3 has three cube roots; each is followed by itself, and at the end a test excludes it. Where Q3 is small, one test excludes the whole disc that holds the three roots (3,344,769 ends). In 1,145,994 further ends the part lies wholly in a place that the theorem leaves out. The tree is written as one hexadecimal number, `decodeTree 0x..`, and the kernel computes the check (`by decide +kernel`). The trees are cut into 5,100,971 pieces, with 33 ends on the average, and every piece has a theorem of its own; longer theorems join the pieces of a file along the cuts.

## What the program does

A tree is a shape (which cut, which root, which test) and numbers: at every node where a root is followed, an approximate cube root q of Q3 and 1 / (3 q^2). **These numbers follow from the box**, so they are not kept; the data hold the shapes, and beside them the few numbers that two kinds of tests have of their own. `program/numbers_of_a_node.py` computes the numbers: Q3 as a polynomial of degree 2 over the box by the steps in `data/charts.json`, then the cube root and two Newton steps for the root that is handed down to the next node. `program/write.py` walks through the shape and writes the text.

The shapes were found by a search. It is not needed here and is not part of this folder: Lean checks every tree again, and a wrong one would be refused.

## How to call it

```
bash make.sh BT5_BCplxS0_c0e1_m0139 OUT          # one file, some seconds
python3 program/write.py --all OUT 32            # all files, 32 at a time
python3 program/write.py --sums 32               # writes nothing, prints module and SHA-256 of every text
python3 program/write.py --list                  # the names
```

It needs Python 3.8 or later without further packages and reads nothing outside this folder.

## The data

* `data/<name>_<set>.xz`: the shapes of a set, one line for each theorem (number, box, shape). The beginning of `program/write.py` explains the signs. Where a test has numbers of its own, they stand in the next line, and after it the corrections (below).
* `data/sets.json`: chart, names and the module with the definitions for each set.
* `data/charts.json`: for each chart the steps that lead from the box to Q3.

## Time

A file of 1.7 MB takes about five seconds on one thread of a busy machine, and one to two seconds on a free processor. All files together took 12 processor hours on the busy one.

## Same bytes on every machine

All computations are with whole numbers, except 1 / (3 q^2), which is computed in single double-precision steps, and the first guess of a cube root, whose digits do not matter. So the same bytes come out on every processor and with every version of Python 3.

The search took the cube roots from the library of its machine and rounded them to 2^-40; here they are computed exactly. In 68,023 of 17,993,547 cases the rounded numbers differ by one. The lines `C` of the data name these cases.

We wrote all 9,243 files with this folder on an AMD processor with Python 3.13.5, and every one has the SHA-256 of our list. Eighty of them, drawn by lot, were also written one by one on an Intel processor, and thirteen of all kinds with Python 3.14 and another C library: the same bytes.

## Compiling

`lean -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`; the option that counts (`Elab.async false`) stands in the text. While Lean compiles such a file it reads only the files that it imports and starts no other program.
