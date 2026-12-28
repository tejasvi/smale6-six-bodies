# Tiles of tubes, written from their boxes, and the pieces that stand on them

Two programs that write 136,409 Lean files of input 35, each byte for byte as it was compiled. `program/` writes the 14,164 files with the tiles,
`program_pieces/` the 122,245 files that test these tiles and put the pieces of the covering together. `bash make.sh MODULE OUT` writes the text of
MODULE to `OUT/MODULE.lean`, `bash make.sh PIECES OUT [LANES]` all 122,245 of the second program at once. Nothing outside of this folder is read.

| names | files | what they are |
|---|---|---|
| `E3UD_<column>_<arm>` | 14,164 | the tiles of one tube: numbers only |
| `E3UC_<column>_<arm>_<number>` | 37,303 | the tests of these tiles, 60 theorems a file |
| `WE3P_<column>` | 3,481 | what follows for the tubes of a column together |
| `H2E3KT_<column>` | 3,481 | no solution of a certain kind lies in its tiles |
| `E3F1P<j>_<piece>`, `E3F1_<piece>` | 28,773 and 3,490 | the tests at the faces of a strip in h, four a file, and their sum |
| `E3FAP<j>_<piece>`, `E3FA_<piece>` | 27,920 and 3,490 | the tests at the faces of a strip in Y0, four a file, and their sum |
| `E3UK<piece>` | 3,467 | the set of the unknowns Y in a strip |
| `AL2E3XK_<piece>` | 3,863 | no solution of a certain kind lies in the strip |
| `E3U_<piece>` | 3,490 | the piece: strip and column together |
| `E3UH_<piece>`, `E3UP80_<list>` | 3,419 and 68 | the piece in the two forms in which later files use it |

## What a file of tiles says

A tube follows one solution of a system of seven equations while the second parameter runs along an arm, a real or an imaginary direction (`rp`, `rm`,
`ip`, `im`; in 120 columns `iq`, `jq`); the first parameter lies in the small range of the column. The way is cut into tiles. For every tile `T<k>_<j>`,
and for every face `F<n>` between two tiles, the file defines

| name | type | what it holds |
|---|---|---|
| `T<k>_<j>`, `F<n>` | `TTile` | the boxes of the two parameters, the centre, an approximate inverse of the matrix of slopes, a box W for each of the seven unknowns and seven boxes Z inside them |
| `PV..`, `V..` | `Nat`, `TVals` | the values of the equations, their expansion along the arm and the slopes over these boxes: 105 boxes, packed into one number |

The files `E3UC_..` read them. There the kernel computes every value anew and compares it (`chkVals`), and tests on them: every solution in W lies in Z
(`chkInZ`); on a face of the tile every solution in W lies in the boxes W of the neighbour (`chkFaceIn`), or its first unknown is not real
(`chkFaceIm`), or the real part of its first unknown lies outside a given range (`chkFaceRe`). So nothing in these files has to be believed.

## What the other files say

The seven equations (`F7_poly`) have seven unknowns z = (W2, W3, ..) and two real parameters x2 and x3. Where W2 and W3 grow without bound together, z
is written with a complex number h and six numbers Y: z = (1/h^2, Y0/h^2, h Y1, .., h Y5); h = 0 is infinity. A piece is a box of x2 and x3 together
with a set of points (x2, x3, z), which has two parts:

* the strip: h in a square around 0 (half width 2^-8, 2^-6, 2^-5 or 2^-4) without 0 itself, and Y or its mirror image (Y0, -Y1, .., -Y5) in a product
  of six boxes;
* the column: the tiles of tubes that follow the solution further out along the real and the imaginary axis of h. There x2 and h are the parameters,
  x3 and Y the seven unknowns.

`E3U_<piece>.pieceFacts` says of this set: it is closed; for fixed x2 and x3 in the box its solutions are bounded; every solution in it over the box
has a neighbourhood whose points over the box all belong to the set; and a solution in it over the box that satisfies the conditions
`KiteSol.InScope`, `CapHolds` and `Cap4th` has real W2 and W3. That a solution exists is not said. The other files bring what this needs:

* `E3UC_..`: for every tile one theorem, proved by `decide +kernel`: the tests `chkVals`, `chkInZ`, `chkFaceIn`, `chkFaceIm`, `chkFaceRe` named above
  give `true`.
* `WE3P_..` puts these theorems together, tests how the tiles lie beside each other (`chkArm`), and proves `colFacts`: the set of the tiles is closed,
  its solutions are bounded for fixed x2 and x3, and a solution in it, with x2 and x3 in the intervals of the column, that does not lie at the inner
  end of an arm has such a neighbourhood.
* `E3F1P.., E3F1_..`: the border of the square of h is cut into parts. For each part interval Newton steps show that no solution of the strip has its
  h there, or that every such solution lies inside of a tile of the column (`chkFFaces`).
* `E3FAP.., E3FA_..`: in the same way no solution of the strip has its Y0 on the border of its box (`chkKFacesU`).
* `H2E3KT_..`, `AL2E3XK_..`: no solution that satisfies `KiteSol.InScope` lies in a tile of the column, and none in the strip (a sign test with a tree
  of one leaf). So the last part of `pieceFacts` is empty here. 373 of the strips in `AL2E3XK_..` belong to no piece of this folder; other files use
  them.
* `E3UK..` names the set of Y of a strip with its mirror image; it is compact.
* `E3UH_..`: every point over the box with 0 < |h| <= 1/R and Y in the set of `AL2E3B<piece>V1` belongs to the piece. `E3UP80_..` repeats `pieceFacts`
  for the pieces of a list, the ends of their boxes written as whole numbers over 2^80.

## How the tiles are written

Everything in a tile follows from the boxes of the parameters and from the seven boxes W. `data/<GROUP>.xz` keeps only these, some 90 bytes a tile where
the text has 9,000 characters; there are 1,805,613 tiles. For each tile `program/tiles.py` computes

1. the centre: the middle of every box;
2. the values: 105 expressions over boxes, with products rounded outwards (`data/trees.json`: the expressions as three lists of steps, every equal part once);
3. the inverse of the matrix of slopes at the middle of its boxes, by elimination in whole numbers without fractions, then rounded to the nearest unit. The
   first writer had it from floating-point arithmetic; 7,166 of its 177 million entries were rounded the other way (by one unit), and `data/` names them;
4. the boxes Z: the image of W under the Newton step, a little wider. For a face Z is W.

All of it is arithmetic with whole numbers (unit 2^-36). So the bytes do not depend on the machine, the processor or the version of Python.

## How the other files are written

`program_pieces/write_pieces.py` reads the boxes of the tiles from `data/` and three small tables from `data_pieces/` (together 89 KB): for a column
its interval of x3; for a piece its box, the half width of its strip and into how many parts the faces are cut; the lists. Its head says how a line is
read. Everything else follows from these numbers. What is tested on which face of a tile follows from the places of the tiles (`links.py`): a face
that a tile of the next step covers, a face on the edge of the tube, the end of the arm. In 88 tubes some tests of the real part of x3 stand at faces
that are not the end of the arm; the table names their places. The tiles whose tests stand in `E3U_..` are those that cross the edge of the strip.

The strips themselves (`WE3P<piece>`, without an underscore), the numbers of the tests at their faces (`E3F1D_<piece>`, `E3FAD_<piece>`) and the files
`AL2E3B<piece>V1` are not written here but by the folder `strips-and-their-faces`.

## Versions and time

Python 3.8 or later, standard library only. A file of tiles takes half a second on one processor and a second to read its table; any other file one or
two seconds, and all 122,245 of them together some ten minutes.

All 136,409 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same. For two of them,
`E3UC_EUc6231k121n020_im_00` and `E3UC_EUc6231k121n020_ip_00`, an earlier list had the sum of a wrong copy; the texts of this folder were compiled and
give the files of the proof.

## To compile them

Lean 4.35.0, one file: `lean --threads=1 -o OUT.olean FILE.lean` (all other options stand in the file). While Lean compiles such a file it reads
nothing but the modules in its import lines; for the files `E3UD_..` these are `WallTubeE3AL2_v1` and `WallTubePack_h4s2port_v1`.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that first wrote it and the short name of its maker. It is part of the compiled file and
stays as it is.