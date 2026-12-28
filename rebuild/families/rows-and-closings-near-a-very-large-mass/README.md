# Rows and closing files near a very large mass ratio

These are texts, not a program: 12,376 files that programs wrote, and 64 files of a library written by hand. `texts.list` holds all 12,440 names, `MAP.tsv` says for each pattern of names what such a file says. Each text has its SHA-256 in the list of the Lean sources. They belong to input 3, beside the folder `families-near-a-very-large-mass`.

## What the files say

Four of the six bodies, numbers 1, 2, 3 and 5, form a *block* with equations of its own (a point of the type `RG.BK`). These files are about blocks in which the masses m2 and m3 are very large compared with m1, while their difference, in units of m1, stays bounded. The parameters there are cut into *rows*, and a row into *pieces*. Over a piece the solutions of the equations, complex ones included, stand in lists of sets; each set belongs to a certificate, a family of solutions over a small box (modules `W0AB.T0K..`).

* **Pieces** (`PMH1T0K.QS`, 10,544 files) go through these lists. For every set they use the test of its certificate (modules `PMH1T0K.F`, `.L`, `.S`, `.SV`). The theorems `kq_..` and `kls` say: every solution in the lists, and its partner with the other sign, lies in the size set, or in one of the sets that the file names as left over (list `op`, each with its partners).
* **Rows** (`PMH1T0K.WS`, 372 files) put the pieces of a row together: the theorems `kill` and `killT`. They and `kls` have two premises: the cell lies in the box of the row, and every branch of the family holds a root of its quartic equation there (`WT1L.BranchRoots3P`, proved in other files).
* **Closing files** (`PMH1T0K.CW`, `.CL`, `.CX`, `.CV`, `.CS`, `.CG`, `.HC` and `.C5..`, 418 files) take sets that were left over and show with sharper tests that they lie in the closed set, together with the solutions of the other sign. Most files for groups of five families (`.C5..`) have a premise: the ends with equal cubes are closed (`GBRest.EdgeClosed GBRest.EqCubesReg`, another theorem of the proof).
* **Families over the cube root of the small parameter** (`PMH1T0L.T`, 1,042 files): the same for 384 families, by a test on tilted boxes. 658 files treat one interval each and show for both signs a criterion (`GoodW`, theorems `gS` and `gN`); 384 join the intervals of a family and conclude that it lies in the closed set (theorem `kw`, with the same premise on the ends with equal cubes).
* **Library** (55 files `PMH1T0K.<name>` and 9 files `PMH1T0L.<name>`): the definitions of the tests and the theorems that say what their answers mean.

**Size set.** A block lies in `F2HD.SizeSet (2528 / 10000)` if this is true of it (`F2HD.SizeOKb`): *if* it fulfils its relations (`RG.BK.Rel`) and m5 is a positive real multiple of m1, *then* its energy E satisfies |E|^3 (|m1| + |m2| + |m3| + |m5|) < (sum of |mi mj| over the six pairs)^3, and |m5| is at most 0.2528 of |m1| + |m2| + |m3| + |m5|. A block whose m5 is not real, or negative, lies in the set without more.

**Closed set.** A block lies in `HDFIN.KW p` if every end of a curve that has this block, six positive masses, the class `p` and 1/20 <= m4 / m0 <= 1 is excluded: a contradiction follows from the facts that the proof has shown for the ends that remain. The definition leaves out three special kinds of ends, which other theorems treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). The size set lies inside the closed set (`HDFIN.size_sub_KW0`).

## Size

The texts lie in one pack of 190 MB (1,040 MB as plain text). The files `PMH1T0K` take less than 10 MB of it. Nearly all the rest are the 658 files `PMH1T0L.T.<..>p<j>`, which hold the trees of their search as long whole numbers.

## How they were written

The rows, pieces and closing files were printed by programs out of the texts of the modules `W0AB` and the lists of finished tests. The files `PMH1T0L.T` were printed out of the trees that a search had found. These programs and the search are not part of this folder.

## Compiling

`lean --threads=1 -DElab.async=false -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`. Lean reads only the files that it imports and starts no other program. In our records a file `QS` or `WS` took 6 to 10 seconds with 9 GB of memory, most of it for Mathlib; a file `PMH1T0L.T.<..>p<j>` 200 seconds on average and at most 27 minutes, with 14 GB; its closing file 8 seconds.
