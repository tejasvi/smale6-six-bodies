# Tubes of escape tiles

`program/write_tube.py` writes the 205,884 Lean files of 59,452 escape tubes from the tables in `data/`. All 205,884 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same.

| names | files | what they are |
|---|---|---|
| `WUD_<table>_<row>_<arm>`, `WXD_..` | 58,336 and 1,116 | the tiles of one tube: data, no theorem |
| `WUC_<table>_<row>_<arm>_<number>`, `WXC_..` | 113,707 and 3,524 | the tests of the tiles, 60 a file |
| `WNP_<table>_<row>`, `WXP_..` | 14,101 and 279 | what follows for the four tubes of a row together |
| `H2EKT_<table>_<row>`, `WXK_..` | 14,542 and 279 | the tiles of a row hold no solution of a certain kind |

## What such a file says

There are seven equations with seven unknowns z = (x3, Y1, .., Y6) and two parameters, x2 and a complex number h. An escape tube is a chain of tiles along one of four arms in h (`re+`, `re-`, `im+`, `im-`), over a small interval of x2. A tile has an interval of x2, a rectangle of h and seven complex boxes W, one for each unknown. The file lists the tiles `T<step>_<part>` of the arm and the tiles `F<number>` on the faces between them and on the edge. Beside every tile stands one large number: the packed values of 105 functions over the tile.

In the files `WXD_..` x2 and x3 have changed places: x3 is the parameter and x2 the first unknown; what is said below of x3 holds there for x2.

The files `WUC_..` and `WXC_..` test these data. They have one theorem for every tile, 60 a file, each proved by `decide +kernel`. It says that these tests of the tile give `true`:

* `chkVals`: the packed number holds the values of the 105 functions;
* `chkInZ`: the image of the tile under an interval form of Newton's step lies inside its boxes Z;
* `chkFaceIn x2 h S`: on the face x2, h of the tile the image lies inside the boxes W of the tile S;
* `chkFaceIm x2 h`: on this face the imaginary part of x3 is not zero;
* `chkFaceRe x2 h lo hi`: on this face the real part of x3 lies outside the interval from lo to hi.

So every solution that has its unknowns in the boxes W of a tile has them in the boxes Z; on a face between two tiles it has them in the boxes W of the next one; on an outer face x3 is not real, or its real part lies outside the interval. That a solution exists is not said there.

A row is an interval of x2; its four tubes are the four arms. `WNP_..` and `WXP_..` put the theorems of the four tubes together, test by `decide +kernel` how the tiles lie beside each other (`chkArm`, `chkArm3`), and prove `colFacts`. It speaks of the set S of all points x2, x3, z that lie in the boxes of a tile:

* S is closed;
* for fixed x2 and x3 the solutions in S are bounded;
* a solution in S, with x2 in the interval of the row and x3 between lo and hi, that does not lie at the inner end of an arm has a neighbourhood in which every point with such x2 and x3 belongs to S.

`H2EKT_..` and `WXK_..` test every tile of a row once more (`chkTileKill` with a small tree, `chkKillM3X`). Theorems of the library say what a passed test means. For `H2EKT_..`: no solution that satisfies the conditions of `KiteSol.InScope` and `CapHolds` lies in the tile (`H2E1HTile.tile_ekill`). For `WXK_..`: every point of the tile has the property `KillPredRealWInScope`, which the closing theorem asks for (`WallTubeE1XK.kill_of_chkX`).

## Why the tables are small

The files have some 64 GB. The tables have 139 MB and keep only the boxes, because nearly everything else follows from them by whole-number arithmetic:

* centres: midpoints of the boxes, rounded down;
* the 7 x 7 matrix R: the inverse of the matrix of midpoints of the slope intervals, rounded to units of 2^-36;
* the boxes Z of a tile T: its Newton image with a margin of one percent and 64 units;
* the boxes W of a tile F: the image of the tile T beside it over the face, or the hull of the images of the two tiles beside it, with a margin of 5 percent and 256 units;
* the packed number: 420 whole numbers of 64 bits;
* the tests of a tile: its faces follow from the places of the tiles, and whether a face is tested on the tile itself or on tiles F of its own is seen from the list of the tiles F.

For the tests and the rows there is one small table more, `data/rows.tsv.xz` (158 KB). It holds for each of the 14,863 rows the interval from lo to hi, the places in the list of tests at which the real part of x3 was taken although the face is not at the end of the arm, and one letter for every tile, its small tree in `H2EKT_..`. The heads of `entries` in `program/write_tube.py` and of `program/write_rows.py` say how a line is read. `data/unused.txt` names 99 files of tests of 66 tubes that would come out too; the proof does not use them, and `ALL` leaves them out.

`program/steps.json` (for `WXD_..` `program/steps_x.json`) holds the 105 functions as short lists of steps (sum, product, half). The head of `text` in `program/write_tube.py` says how a line of a table is read. All numbers are in units of 2^-36.

The matrix R was computed in floating point when the files were made. The program computes it in plain double arithmetic in a fixed order, so it gives the same digits on every machine. In 958 places (in 935 files, as a rule one number each) the first computation had rounded a number of R to the other side; the last column of the tables names these places.

## Head comments

The comment `/-! .. -/` at the head of a file names its maker and the program that first wrote it. It is stored in the compiled file, so it stays as it is. There are four forms (`program/frame1.txt` to `frame4.txt` for the data, `program/tests1.txt` to `tests4.txt` for the tests; the fourth is that of `WXD_..` and `WXC_..`); those of the rows lie in `program/heads`.

## Versions, time, options

Python 3.9 or newer, nothing but its standard library. A file of data takes .1 to 3 seconds, every other file one or two; all together some seven processor hours, the files of tests and of rows alone (`bash make.sh TESTS OUT`) some twenty minutes of one processor. Lean 4.35.0; the files were compiled with `--threads=1`. While Lean compiles such a file it reads nothing but its imports.
