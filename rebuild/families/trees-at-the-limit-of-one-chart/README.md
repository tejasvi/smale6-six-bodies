# Trees at the limit of one chart

This folder writes 261,659 Lean files byte for byte: 20 GB of text out of a table of 125 KB. All of them are used in input 35.

* `AL2E3ZP<box>c<column>_s<part>`, one tree also as `AL2E3ZXP..` (255,733 files): the parts of 3,949 trees, with up to 32 leaves each.
* `AL2E3ZP<box>c<column>` (3,949 files): a whole tree, put together from its parts.
* `P2G3X.E3M.<box>.s<part>`, `P2G3X.E3L..`, `P2G09.E3M..`, `C1819V.E3M..`, `SPSA58B.E3M..` (1,977 files): the parts of 100 trees of the same kind in four other packages. The files `K` beside them and the
  files that join them are short and go out as texts, in other folders.

The other files with names `AL2E3..` stand in the folder `trees-at-the-limit-of-one-chart-as-texts`.

## What the files say

The reduced equations of a symmetric configuration (`KiteSol`) have two real parameters, 0 < x2 < x3, two real masses and complex unknowns, among them W2 and W3. At one of
their ends W2 and W3 go to infinity together and W3/W2 tends to a number that is neither 0 nor 1. There a chart takes over, with a small
parameter h and six unknowns Y: W2 = 1/h^2, W3 = Y0/h^2, and the other unknowns are h Y1 to h Y5. At h = 0 its equations are the limit problem of this folder.

A tree belongs to a box of (x2, x3). The box is halved in x2 or in x3, again and again, until one test holds on each small box (a leaf). The theorem of a tree is `T_ok`, that of a part `S_ok`: Lean's
kernel has computed that the test (`checkTree`, `checkTree2`) gives `true` on all leaves. The soundness theorems (`checkTree_sound` in `AL2E3ZPLeafV1`, `checkTree2_sound` in `E3ZPSoundV2_e3union1` and in
`P2G3X.Kit.E3Z2SoundV1`) make of it: for all parameters in the box and every solution Y of the limit equations, Y or its mirror image (Y0, -Y1, ..., -Y5) lies in six given rectangles, and Y0 in the interior of the
first one. The rectangles come from the tube of a known branch of solutions, modules `WE3P..`, or stand in the file `K`. In the tree `AL2E3ZXPW4bbaaLc0` all six are the point 0, which has no interior: there the
limit equations have no solution at all.

## What stands in a leaf

At the limit five of the six unknowns are square roots of expressions in the sixth and in x2, x3. With zeta^2 = 1/Y0 one of the two equations that are left is a quintic for zeta without terms of degree 4 and 1, one quintic for each of
eight choices of signs. A leaf has four square roots, each with a proved radius, and for each quintic a list of discs, one about each root (one about two roots where these are close together), with the numbers of Pellet's test, which
shows that the disc holds exactly as many zeros as is said. As they are five in all, there are no others. On each disc the other equation is then shown to have no zero (`false`), or the solution lies in the rectangles (`true`).

All these numbers are a function of the leaf's box, and `program/leaf.py` computes them: the roots of the middle quintic in double precision, rounded to 36 binary places, then the rest in whole numbers.

## How to call it

```
bash make.sh AL2E3ZPR1E3y02536c0_s0 OUT          # one file: OUT/AL2E3ZPR1E3y02536c0_s0.lean
bash make.sh --part AL2E3ZPR1E3y02536c0 OUT      # one tree with all its parts
bash make.sh --list                              # all names
```

Plain Python 3 is enough, no numpy and no other package; nothing outside this folder is read. A file takes up to a second and a half.

## The table

`data/columns.tsv.xz` has one line for each of the 4,049 trees, with nine fields: name; edition of the text (one letter); the largest number of leaves in a part; the branch whose tube is used (for the four
other packages the name of the box); the four ends of the box, whole numbers over 2^36; and the tree as a word: from the root on, `x` = halved in x2, `y` = halved in x3 (the lower half comes first), `.` = a leaf.
All trees together have 2,113,879 leaves.

Where to halve was found by a search: a box on which the test did not hold was halved. The search is not needed here and is not part of this folder. Lean checks that the leaves fill the box and that the test holds on each.

## The same bytes on every machine

The roots were first found with `numpy.roots`. They stand in the text in the order in which its iteration finds them, and for two roots x + i y and -x + i y this order hangs on the last digit, sometimes on the sign of a zero. So
`program/roots5.py` goes through the same steps (balancing, the shifted QR iteration, reflections and quotients as LAPACK does them) one operation after the other in double precision, and `program/from_glibc.py` and
`program/from_python.py` take the size and the square root of a complex number as the C library and Python did. So the digits are those of numpy, and the same on every machine.

We made all 261,659 files with this folder and compared their SHA-256 with the published list: all are the same. That took some 13 hours of one processor. Samples of every edition were made with Python 3.10 to 3.14, and on Debian 13 with nothing
but its own Python: the same again.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean` with the files that a text imports on `LEAN_PATH`. Lean 4.35.0. For some of the files it was not noted whether they were compiled with this option. While Lean compiles
such a file it reads only the files that it imports and starts no other program.

## What does not repeat to the byte

Nothing known. The head comments name the programs that wrote the files first, and their makers; they are stored in the compiled files and stay as they are.
