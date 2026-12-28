# Sheets of one solution over small rectangles of two parameters

32,675 modules of input 35, all names that begin with `SPS56.`. The program writes each Lean text again, byte for byte.

    bash make.sh SPS56.L8365r015u0at2R.S000 OUT        one text (3 seconds, most of it for compiling; the next ones less than half a second)
    bash make.sh all OUT 48                            all of them, 6.2 GB, with 48 processes: 18 seconds
    bash make.sh sums OUT 48                           no texts, only OUT/sums.tsv with the SHA-256 of each

It reads nothing but its own folder. It needs python3 (nothing else) and a C++ compiler. Tried on two kinds of x86-64
processors with g++ 15.2 and python 3.13 and 3.14. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3
when one differs.

## What such a file says

The system is `F7_poly`: seven equations for seven complex unknowns, with two real parameters x and y. One solution is followed over a small
rectangle of (x, y).

* `SPS56.<rectangle>.S000`, `S001`, .. (18,026 files): tiles, 352,991 in all. A tile is a smaller rectangle with a centre (for each of the
  7 unknowns of a chart a polynomial of degree three in the two parameters), an inverse matrix that is only nearly right, scales and two
  radii, all as integers in the unit 2^-80. For each tile stands the theorem that the test `checkTileG` of the library answers yes, or, for
  663 tiles, that this test or `checkTileZ` does; the kernel computes it.
* `SPS56.<rectangle>.Tree` (14,649 files): a tree of cuts whose leaves are these tiles, and the theorem `tube_ok`: `ValidTubeIS4` for the
  rectangle and the tube made of all its tiles. That is: the tube is closed; over every pair of real parameters it holds finitely many
  solutions of the system; for every pair in the rectangle and every solution in the tube over this pair, the tube holds all points near
  that solution that stand over the rectangle; and every solution in the tube has the property `KillPredRealWInScope`, the exclusion that the
  proof of input 35 uses.

The charts (R1, R1N, R2, R2N, R3, R3S, R5) are the same system in other unknowns. `H2bP2FinalV1` uses the files, most by way of `SPSENZ` and
`ZJN9405`.

## How the numbers of a tile come back

A tile has 455 integers. Kept are its rectangle, its solution at the centre, the two radii, the scales (as differences to the size of the
solution) and eight small numbers. The other 420, the polynomials and the matrix, are computed again:

1. `program/programs.txt` holds the equations of the seven charts (R1, R1N, R2, R2N, R3, R3S, R5) as straight-line programs.
   `program/charts_to_programs.py` made it from the Lean texts of the library.
2. `program/tile_numbers.cpp` takes the inverse of the Jacobian at this solution, then the polynomials degree by degree, then the linear parts of
   the matrix. It uses plain double operations in one fixed order, fused only where it says so, so every processor with a fused
   multiply-add (since about 2013) gives the same integers.
3. The searches that found these tiles used numpy; its matrix routines (OpenBLAS) have two orders of operations, and one number a tile says
   which. The products are written out in these orders (licence notice in the head of the file). What still differs, mostly in
   the constant part of the inverse, is kept as a difference in units of the last place.

`data/blocks.xz` holds 148 blocks, one after another (an ordinary .xz file). The parts of a block are: the names, the texts around the tiles
with one mark for each tile, and the columns of the kept numbers, digit by digit in base 128. `data/index.tsv` has the first module, place,
length, number of modules, number of tiles and lengths of the parts of each block. 109 MB in all, 283 bytes a tile; the texts have 6,180 MB.

A difference cannot make a wrong tile right: the kernel tests the integers of the text, not where they came from.

## Tested

All 32,675 texts were written from this folder and compared by SHA-256 with the texts that were compiled: all equal.

## To compile them

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing but the modules that it imports and starts no program. The largest
text has 1.6 MB. The files `Tree` have one short comment before their last theorem; it names nobody.
