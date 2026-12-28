# Columns, charts, and steps between cells

Pieces of the cover of the parameter plane in input 35: columns of small boxes along the walls, tubes about single zeros in special charts, cells put together from tubes, and the steps from one cell to the next.

These are texts, not a program: 20044 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All but 16 of them are used in input 35, below the theorem of the module `H2bP2FinalV1`.

## Kinds of files

* 14101 files `WNP_.*`: one column of small boxes along a wall of a cell: the records of its tiles and faces pass their tests, and the facts of the column follow (theorem colFacts : ColFactsN).
* 871 files `P2C93A\.N\..*`: up to 64 cells as records EscCell: a box, the tubes over it, and that every zero over the box outside of these tubes is bounded.
* 373 files `P2C93A\.E\..*`: up to 64 steps between two neighbouring cells as records EEdgeEE: a common point of both boxes at which every zero in the tubes of the first cell lies in the tubes of the second.
* 20 files `P2C93A\.(?![NE]\.).*`: tubes of other families restated on smaller boxes, for the cells and steps of the same family.
* 583 files `P2G14K\..*\.S[0-9]+`: small boxes of a tube in a chart, and the kernel computes that their tests hold.
* 435 files `P2G14K\.(?!.*\.S[0-9]+$).*`: the tree of boxes of such a tube and that its image is a valid tube (theorem tube_ok).
* 80 files `P2G21K\.E3PBoxG.*`: the box, the numbers and the tube of such a zero as one record for the files above.
* 1120 files `P2G21K\.(?!E3PBoxG).*`: one zero in a chart of fourteen unknowns over a small box of parameters: the numbers, the test row by row, the tube about the zero, expressions with positive real part, and the facts that exclude the box.
* 25 files `P2G(?:01|04|06|12|20)K\..*`: tubes and steps at single cells, put together from the pieces of other families.
* 1154 files `Z4C6\..*\.S[0-9]+`: small boxes of a tube in a chart: each passes its test, and the expressions that must not vanish are bounded away from 0 on it, computed in the kernel.
* 471 files `Z4C6\.(?!.*\.S[0-9]+$).*`: parts of the tree of boxes of such a tube, and that the tube and its mirror image are valid tubes.
* 684 files `Z4C93\..*`: at single points: a pair of zeros in the tube of one cell lies in the tube of the next cell.
* 96 files `Cp2h[34]Col\.[A-Z][0-9]+\.(?:K|L|Trees|Tubes)`: tubes about an ordinary and an explicit collinear zero: the lists and trees of their boxes, and the four facts of a valid tube for each (theorems tube_ok). The small boxes themselves are written by the program in the folder `trees-of-pairs-near-collinear-solutions`.
* 15 files `Cp2h[34]Col\.(?![A-Z][0-9]+\.(?:D[0-9]+|K|L|Trees|Tubes)$).*`: single points at which such a tube passes into the tube of a neighbouring cell.
* 10 files `P77NX\..*`: boxes, a cover and the sources of zeros of one region close to a wall, for a statement beside the 39 inputs.
* 6 files `Z3C13\..*`: one chart at a corner and the calculation in it: its steps and data, the value of each step, and tubes about its zeros.

## Size

About 7.9 GB before packing, 5.9 GB of it in the 14,101 files `WNP_*`. Those are written after a few patterns; one by one they pack to about a twenty-fifth of their size, side by side to less.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

In the lines of the map that say "stored head changed" the head comment of some files names a folder, a machine or a word of the way the file was made. A neutral word takes its place, the number of lines stays. The other heads name only the maker or the program that wrote the file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 20,044 files 3,264 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
