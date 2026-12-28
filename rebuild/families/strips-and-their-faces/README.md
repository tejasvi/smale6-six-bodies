# Strips and the tests at their faces

`program/write_strips.py` writes 24,689 Lean files of input 35 out of three tables in `data/`: 3.6 GB of text out of 5 MB. `bash make.sh MODULE OUT`
writes the text of MODULE to `OUT/MODULE.lean`, `bash make.sh ALL OUT [LANES]` all of them. All 24,689 files were written by this folder and compared
with the published list of SHA-256 sums: every one is the same.

| names | files | what they are |
|---|---|---|
| `WE3P<piece>` | 3,996 | a strip: its numbers and the tests of these numbers |
| `E3F1D_<piece>`, `E3FAD_<piece>` | 3,490 each | chains of interval Newton steps at the faces of a strip: numbers only |
| `AL2E3KF<piece>D`, `..P<j>`, `AL2E3KF<piece>` | 2,667 | chains, their tests and what follows, for 373 strips that have no column of tubes |
| `AL2E3PF<piece>V1` | 372 | such a strip as a piece of the covering |
| `AL2E3B<piece>V1` | 3,827 | at infinity itself every solution lies inside of the strip |
| `H2NUL_<piece>`, `H2EUL_<piece>` | 2,743 and 649 | outside of a set that holds the strip the solutions are bounded |
| `H2NUW_<piece>`, `H2EUW_<piece>` | 2,781 and 674 | outside of a set that holds the piece `E3U_<piece>` the solutions are bounded |

The columns of tubes that go on from the strips, the tests of the chains `E3F1D_..` and `E3FAD_..`, and the pieces `E3U_..` are written by the folder
`tiles-of-tubes-by-their-boxes`.

## What a strip is

The seven equations (`F7_poly`) have seven unknowns z = (W2, W3, ..) and two real parameters x2 and x3. Where W2 and W3 grow without bound together, z
is written with a complex number h and six numbers Y: z = (1/h^2, Y0/h^2, h Y1, .., h Y5). For h and Y there are seven equations (`e3G`) that keep a
meaning at h = 0, that is at infinity. A strip has a box of x2 and x3, a square of h around 0 and a product K of six complex boxes for Y.

`WE3P<piece>` holds the numbers of a strip (`P0`): these boxes, the parts into which x3 and the real part of Y0 are cut, and for every part five pins:
the first five equations give Y1 .. Y5 up to the sign as square roots, and a pin is the middle of a small box around such a root with four bounds.
For the parts together there are boxes with a matrix and weights. The kernel tests them all: `P0_ok` says that `chkPStrip2` or `chkPStrip4` gives
`true`, `P0_int` that `chkInterior` does. From this the library derives that for fixed x2 and x3 there is a number r > 0 so that |h| >= r for every
solution with h not 0 in the square and Y in K (`pstrip2_rho`, `pstrip4_rho`), so its W2 and W3 are bounded.

## What a chain is

A face of the strip is the part of its border where h lies on the border of the square, or Y0 on the border of its box. Every face is cut into parts.
On each part a chain starts with the seven boxes of x3 and Y0 .. Y5. A step takes the part of a box that an interval form of Newton's step leaves:
first up to ten steps with one equation and one unknown (`LStep.d1`), then steps with all seven (`LStep.kr`). The chain ends when nothing is left, then
no solution of the strip lies on this part of the face; or, in `E3F1D_..` only, when the boxes lie inside of a tile of the column, whose names stand in
`Ts`. The kernel computes every step anew when it tests the chains, so nothing in them has to be believed.

`AL2E3KF<piece>.hint` puts the chains of a strip without a column together: every solution over the box with h in the square and Y in K has h and Y in
the inside of them.

## What the short files say

* `AL2E3B<piece>V1.hE3_V4`: for x2 and x3 in the box, every solution Y of the equations at h = 0 lies in the inside of the set that K and its mirror
  image (Y0, -Y1, .., -Y5) make together. It uses the strip and a tree from `AL2E3ZP<piece>c0`.
* `AL2E3PF<piece>V1.pieceFacts`: the set of the points (x2, x3, z) of a strip without a column is closed; for fixed x2 and x3 its solutions are
  bounded; every solution in it over the box has a neighbourhood whose points over the box belong to it; and a solution in it that satisfies
  `KiteSol.InScope`, `CapHolds` and `Cap4th` has real W2 and W3.
* `H2NUL_..`, `H2EUL_..`, theorem `hR_node`: let U be a set that holds all points over the box with 0 < |h| <= h1 and Y in a set K, and let K hold the
  solutions at h = 0 in its inside. Then the solutions over the box that lie outside of U are bounded (`HROut`).
* `H2NUW_..`, `H2EUW_..`, theorem `hR_node_full`: the same for every U that holds the piece `E3U_<piece>.piece`, with K taken from `AL2E3B<piece>V1`.

## Why the tables are small

Everything in a chain follows from the strip by whole-number arithmetic in units of 2^-36:

* the first boxes: those of the strip, with h and Y0 on the part of the face;
* the centre of a step: the middle of the box, rounded;
* its factor: the inverse of the middle of the slope, or of the 7 x 7 matrix of slopes, rounded to the nearest unit (`program/tiles.py`, the file of the
  folder `tiles-of-tubes-by-their-boxes`, with elimination in whole numbers);
* the new box: products rounded outwards, then the common part with the old box.

`data/faces.jsonl.xz` (100 KB) keeps only where the faces are cut, how many steps every chain has and in which tile it ends. The first writer had the
factors from floating-point arithmetic; in the 6.4 million steps 2,400 numbers were rounded to the other side, and the table names them.
`data/small.jsonl.xz` and the frames in `program/heads` give the short files; their numbers are those of the strip. `data/strips.jsonl.xz` (5 MB) holds
the strips themselves; their pins and matrices were chosen once and are stored as they are. The head of `program/write_strips.py` says how the lines are
read. The bytes do not depend on the machine, the processor or the version of Python.

Not written here: the 365 files `AL2E3HR..` and 28 files of these names that have another form (`WE3PW1X_490`, `AL2E3KFSplitV1` and 26 short ones). They
stand among the texts.

## Versions, time, options

Python 3.8 or later, nothing but its standard library. A file with chains takes one to three seconds, the longest some ten, any other file about a
second; all together 1.6 processor hours. Lean 4.35.0: `lean --threads=1 -o OUT.olean FILE.lean`. While Lean compiles such a file it reads nothing but the
modules in its import lines.

## Stored heads

The comment `/-! .. -/` in a file names the program that first wrote it and the short name of its maker. It is part of the compiled file and stays as it
is.
