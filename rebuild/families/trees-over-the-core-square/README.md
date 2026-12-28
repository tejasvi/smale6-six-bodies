# Trees over the core square

A program that writes 11,495 Lean files of input 35, `HpB1cRK3S1_..` and `HpB1cRK3S2_..`, each byte for byte as it was compiled.

## What such a file says

Two square roots a, b and c, d belong to each of two points W2, W3 of the complex plane and to a real number x (and x + t, with t > 0): seven equations
(`F7_poly`) tie them together. At each of two sites a box of six dimensions is given: x, t, and the real and imaginary parts of W2 and W3. A file treats one
part of this box. It holds a tree: the part is halved, side by side, until one simple test holds on every piece. The theorem at the end is

    ok : checkTree3P spec <part of the box> tree = true

(`checkTree3` in the files of the first site), a computation in Lean's kernel, cut into chunks of at most 48 leaves. What it means is
`checkTree3_sound` in the library module `HpB1c.RKCheckSoundV3`: every solution of the seven equations with x, t, W2, W3 in the part and with a, b, c, d in the
rectangles of the site lies strictly inside them, and it is excluded: the ratio of two masses that it would need is not a real number from 0 on (`KillAt`).

| letter in `data/` | test that closes a leaf |
|---|---|
| `k` | the ratio itself is bounded away from the numbers from 0 on |
| `e`, `r` | one of two combinations of the equations is not zero on the piece |
| `E`, `R` | the same two after division by the distance of W2 and W3 |
| `x`, `y`, `z` | a test that also holds where W2 and W3 come together, with a constant K, 2 K or 4 K |

Three pieces were too large for one file (`HpB1cRK3S2_P088_07`, `_P172_08`, `_P173_03`): 76 files `.._s00`, `.._s01`, .. hold their parts, and the piece
itself only puts them together. The two files `HpB1cRK3S1_Tree` and `HpB1cRK3S2_Tree` put all pieces of a site together: `tree_ok : checkTree3 spec root tree = true`
over the whole box (20,454,754 leaves for both sites).

## What the program does

`bash make.sh MODULE OUT` writes the text of MODULE to `OUT/MODULE.lean`. It reads nothing outside of this folder.

A leaf holds linear models of the four square roots over its piece with bounds for their errors, and the constants of its test, up to some 640 digits.
All of it follows from the piece. `data/<TABLE>.xz` keeps only the way to the part (sides and halves) and the tree, one letter a node. For each leaf
`program/leaves.py` computes

1. the four square roots at the centre of the piece and their slopes, as ordinary doubles;
2. the bound of the error of each linear model, from the equation of the square root, in whole numbers (unit 2^-80), rounded outwards;
3. the constants of the test, in whole numbers.

The square roots are the only step with floating-point numbers. The first writer took them from the C library; the program writes out the same steps
(`hyp`, `csqrt`), so the bytes do not depend on the machine, the processor or the version of Python. `data/spec.json` holds the two boxes, the rectangles and,
for each square root, a point near the one that is meant.

## Versions and time

Python 3.9 or later, standard library only: half a second a file on one processor, 5 seconds at most, less than .1 GB of memory; all files 3.2 hours of one
processor. The texts have 13.7 GB, the tables 7 MB.
All 11,495 files were written once more by this program and compared with the SHA-256 of the texts that were compiled: 11,495 of 11,495 equal.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -o OUT.olean FILE.lean` (the options stand in the file). A piece reads nothing but library modules; a file that puts
parts together reads their compiled files first.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that wrote it. It is part of the compiled file and stays as it is.
