# Files with tiles, of 76 families

19,328 modules of input 35 whose texts hold certificates of the kind "tile". The program writes each Lean text again, byte for byte
as it was compiled, but for one line of comment in 2,212 of them (see "Neutral heads").

    bash make.sh MODULE OUT         one text, as OUT/<its path>.lean
    bash make.sh all OUT 16         all of them, with 16 processes
    bash make.sh sums OUT 16        no texts, only OUT/sums.tsv: module and SHA-256 of its text

It reads nothing but its own folder. It needs python3 (no further package) and a C++ compiler. Every text is compared with its SHA-256 in
`data/sums.tsv.xz`; if one differs, the program says so and ends with code 3.

The names stand in `names/`, by what the files say: `tiles` 6,093, `trees` 2,794, `parts` 469, `links` 8,719, `other` 1,253. Three families
are here as a whole (`P2G19E6`, `P2C7339`, `P2WMME6`), two but for a few modules (`Z4C6` 10, `P2G12C` 4); of the others only files that hold a tile are here,
and of `P2G12X` some more.

## What the files say

A kite of four bodies is described by two real parameters (x2, x3) and seven complex unknowns, which are a zero of seven equations; its two free masses
M2, M3 follow from them. A solution is *in scope* if 0 < x2 < x3, M2 > 0, M3 > 0 and M3 (x3 - x2) < 2 x2 (`InScope`).
One zero is followed over a rectangle of the two parameters, cut into smaller rectangles, the tiles.

* **tiles**: a tile holds a cubic polynomial for the zero, an approximate inverse of the derivative, two radii and seven weights, all as whole numbers in
  units of 2^-80. The kernel computes the test `checkTileG` on them (in the chart `R6` also `checkNZTile`: two factors are not zero). By the library a tile
  that passes has exactly one zero in its tube over every point, and this zero has real W2, W3 (its first two unknowns) or comes from no solution in scope.
* **trees**: the tiles of a rectangle, the seams between neighbours, and `ValidTubeIS4`, four facts about the tube over the whole rectangle or about its
  mirror image (closed; finitely many zeros over each point; every point of the box near one of its zeros belongs to it; each of its zeros has real W2, W3
  or comes from no solution in scope).
* **parts**: a part of such a tree, all its tiles pass the test.
* **links**: two rectangles have a point in common. Every zero over that point that lies in a tube of the one (or in its mirror image, or in another piece)
  lies in a tube or piece of the other (`ToAny`, `XferP`, `PairLink` and the same written out). It is shown by small tiles at that point.
* **other**: tests and small facts for such links; in 20 files, that over a box every zero outside its listed pieces has bounded size.

## How the numbers of a tile come back

A tile has 455 integers. Kept are its rectangle, its zero at the centre, the two radii, the weights (as differences to the size of the zero) and eight small
numbers. The other 420, the polynomials and the matrix, are computed again:

1. `program/programs.txt` holds the equations of the charts (R1, R1N, R2, R2N, R3, R5, R6; R3S and R3K have the equations of R3) as straight-line programs.
   `program/charts_to_programs.py` made it from the Lean texts of the library.
2. `program/tile_numbers.cpp` takes the inverse of the derivative at this zero, then the polynomials degree by degree, then the linear parts of the matrix. It
   uses plain double operations in one fixed order, fused only where it says so, so every machine gives the same integers.
3. The searches that found these tiles used matrix routines with two orders of operations; one number a tile says which. What still differs is kept as a
   difference in units of the last place.

`data/blocks.xz` holds the blocks, one after another (an ordinary .xz file): the names, the texts around the tiles with one mark for each tile, and the
columns of the kept numbers. `data/index.tsv` has the first module, place, length, number of modules, number of tiles and lengths of the parts of each block.
224,132 tiles, 123 MB in all; the texts have 4,585 MB.

A difference cannot make a wrong tile right: the kernel tests the integers of the text, not where they came from. The zeros themselves came from a search
in floating point numbers that is not part of this folder.

## Neutral heads

In 2,212 texts the comment at the head named a folder of ours; a neutral line stands in its place, nothing else is changed. The compiled files keep the first
form as a comment. `CHANGED.tsv` lists these modules with both SHA-256 (as compiled, as written here); `data/sums.tsv.xz` has the sums as written here.

## Tried

In a bare Debian 13 (Python 3.13.5, g++ 14.2) this folder made all 19,328 texts on an Intel processor and on an AMD processor, half a minute with 16 processes, and all
are equal to the sums in `data/sums.tsv.xz`.

## Compiling

Lean 4.35.0. The options were not collected; `MAP.tsv` has the usual ones with a question mark. The files read no data file and start no program.
