# Trees of tiles near infinity, input 35

This folder writes 30,378 Lean files, all modules whose names begin with `H1bTiles.` (27,038), `H1bFold.` (2,254) and `H1bF2BT.` (1,086). They are used in input 35, below the theorem `GBC127B1.HpPkg1FinalV2`.

## What the files say

The equations of this part (`F7_poly`) are seven polynomial equations in seven complex unknowns `W2, W3, v02, v12, v03, v13, v23` with two real parameters `x2, x3`. Some of their solutions run off to infinity: `W3` grows without bound. Near such a point these files use other unknowns `(s, k, q02, q12, q03, q13, q23)` with

`W2 = k / s^2`, `W3 = 1 / s^2`, `v = s q`,

in which the equations stay regular at `s = 0` (they stand at the head of `program/tiles.py` and in `H1bFold.BChkV1`). One zero of them is followed over a rectangle of the parameters. The rectangle is cut into halves again and again, and over each piece there is one tile: a cubic polynomial for the zero, an approximate inverse of the matrix of derivatives that depends linearly on the parameters, two radii (a narrow and a wide tube round the polynomial) and seven weights.

| kind | files | names | content |
|---|---|---|---|
| tiles | 30,032 | `<tree>.K<n>` | up to 64 tiles with their numbers. For each of them the test `checkTileB`, one evaluation in whole numbers: seven rows of a Krawczyk test over the rectangle of the tile, `s` is not zero in the wide tube, and signs in the narrow tube that no solution in the scope of this case can have. Then: the tiles cut the rectangle of the file exactly (`box_ok`), neighbouring tiles fit along every cut (`seamsF_ok`), and all of them pass the test (`allB_ok`) |
| joins | 124 | `H1bFold.NT.<tree>.S<n>` | the same three facts for some files of tiles put together |
| trees | 130 | `<tree>.All` | the same three facts for the whole rectangle of the tree: `cover_fuel`, predicate `CoverFuelB` |
| tubes | 8 | `<tree>.Tree` | what follows for the solutions: `tree_tube`, predicate `ValidTubeIS4` |
| cells | 34 | `H1bFold.C<n>.Tube` | all trees of one rectangle: a set `U<k>` for each of its zeros with `ValidTubeIS`, and the list of these sets |
| links | 39 | `H1bFold.E..` | at one point on the border of two rectangles: a solution that lies in a tube of the one lies in the matching tube of the other |
| boxes | 2 | `H1bFold.S37..` | at one point: a small box of the seven unknowns lies in a tube of the tree |
| tests | 9 | `H1bFold.BChkV1` and others | written by hand: the test, the proof that it is right, the rules for putting trees together |

`ValidTubeIS4 xLo xHi yLo yHi U` says four things about the set `U` of points (parameters, unknowns): `U` is closed; over every pair of parameters it holds finitely many solutions of `F7_poly`; every solution in it over the rectangle is an inner point of `U` over the rectangle; and for every solution in `U` the predicate `KillPredRealWInScope` holds: it is one of the two trivial ones, or `W2` and `W3` are real, or the masses that belong to it are not real, are negative or break a further inequality, or no solution in the scope of this case has these coordinates. The step from the tests to these facts is `sheetTubeB_validTubeIS4` in the module `H1bKCyl1.BTubeV1`, which is not in this folder.

## How to call it

```
bash make.sh H1bTiles.C1989R18.K2482 OUT     # one file, a third of a second
bash make.sh all OUT                         # all files, half an hour
bash make.sh all OUT 64                      # with 64 processes, half a minute
bash make_many.sh NAMES OUT 64               # the files that the file NAMES names, one name a line
```

It needs Python 3 without further packages (used with 3.13 and 3.14; before 3.13 it is slower, because the fused steps are then done with fractions). Nothing is read outside this folder.

## What the program does

For every tile the table holds the zero at its centre, fourteen numbers in double precision, the two radii, the weights and the remark behind its box; for every file its rectangle and the shape of its tree. The other 434 numbers of a tile, the polynomial and the inverse, are computed: the inverse of the matrix of derivatives at the centre, three rounds that give the polynomial degree by degree, and differences of the matrix at four points for the linear parts of the inverse. All steps are single operations in double precision in a fixed order (`program/tiles.py`, `program/linear.py`), then each number is written as a whole number of units of 2^-80. 321,833 tiles are written in this way.

The files were made on two kinds of processors, whose library for matrix products adds in another order; the table says which, and `linear.py` does both on every computer. The order of its steps follows OpenBLAS, LAPACK and numpy (BSD licence; notices in the head of `program/linear.py`, texts beside it). In 19,740 tiles a part of the zero is so small that the text does not hold all of its digits; there 42,063 of the numbers that follow are a unit of the last place off, and these places are listed.

The 346 short files (all kinds but the first) are kept as they are in `data/other.xz`.

`make_file.py` holds every file of tiles against the first 16 digits of its SHA-256 and stops with a sentence if a computer should give other last digits.

## Where the zeros come from

They were searched, not derived: the zero was followed by Newton steps over a grid of the rectangle, and a piece was cut into halves until the test held for it and for the seams with its neighbours. Nothing about this search enters the proof: Lean checks the test again, and a wrong number would be refused. The search is not needed to write the texts and is not part of this folder.

## Same bytes, and neutral heads

All 30,378 files were written with this program from this data and compared with the texts of the proof. `make_many.sh` with the names of all files wrote the same files. In 30,298 of them something was taken out of a comment, on the same number of lines, and nothing outside of the comments is changed: in 30,294 files the head names the program that wrote the file first, and the folder in which it lay is taken out (in 128 of them the colon behind the name went with it); in the four files written by hand `H1bFold.BChkV1`, `H1bFold.BEdgeChkV1`, `H1bTiles.SupV1` and `H1bTiles.SupChainV1` it is the same folder or a few words that named another part of the work. `data/new_sums.tsv.xz` gives for each of these files the SHA-256 in the published list and the SHA-256 of the text as it is written here. The other 80 files have the sum of the list. Lean keeps a head comment, so the compiled files of these texts differ from the published ones in it. The map says "stored head changed".

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. To compile a file, Lean needs the files that it imports; the files of tiles import only `H1bTiles.SupV1`, which is written by this folder too. None of the files was compiled again for this folder; only the texts were compared. No file reads or starts anything else while it compiles.

## What does not repeat to the byte

Nothing known.
