# Tiles of solution sheets on fifteen boxes beside the walls

A program with its tables. It writes the 1,484 Lean files `AL2FK_<wall>_<number>` of input 35, byte for byte, without any library besides Python.

## What the files say

Seven complex equations `F7` in seven unknowns with two real parameters `x2`, `x3` are followed over fifteen boxes of the parameters, those next to the walls of the region (`w00` to `w14`; `w13x`, `w13f`, `rf1`, `rf2` are later refinements). Each box is cut into cells. A solution that moves with the parameters is a sheet. For every sheet a cell is cut into tiles, and over each tile a cubic polynomial in the two parameters stands for the solution.

A file holds up to 768 tiles, 1,122,915 in all. They stand in groups of at most 12 (`AL2F_<cell>_S<number>`). Each tile `t<k>` is one whole number that packs 455 others: the small box, the cubic model, an approximate inverse of the matrix of derivatives with entries linear in the parameters, the radii of the tube, the kind of the test. Two theorems belong to a tile, both computed by Lean's kernel:

* `t<k>_ok`: the test `checkTileHybR3` on these numbers answers yes. It is a Newton-Kantorovich test for a zero of `F7` in the tube over the whole tile, together with one of five reasons why this zero does not count for the problem (`killKind`: 0, 1, 2, 3 or 5);
* `t<k>_nz` (for the sheets that need it): the test `checkD0D1Nz` answers yes: the two expressions `d0`, `d1` of the equations do not vanish on the tile.

What the tests mean is proved elsewhere. The files `AL2F_<cell>_Tree` put the tiles of a cell together: they fill the cell and fit along their sides (`checkCoverFuelHybR3`).

## How to call it

```
bash make.sh AL2FK_w01_0009 OUT      # one file, a few seconds
bash make.sh all OUT 8               # all 1,484 files with 8 processes, 13.5 GB, some one and a half processor hours
```

It needs Python 3 alone. Python 3.13 or newer is best, it has the fused step `math.fma`; with an older one the program takes exact fractions instead and is some fifteen times slower. On a processor without the fused step the C library replaces it, and some versions of it round a few ties in another way; the program holds every text against its sum and says so. Nothing is read outside this folder.

## What is computed and what is data

434 of the 455 numbers of a tile follow from its box and from the solution at its centre. They were computed in one of two ways, and here they are computed again, digit for digit, on every machine whose processor has the fused step (x86-64 since about 2013, and later kinds):

* in double arithmetic, by a program that used a numerical library. `program/tile_numbers.py` writes out every step of that library in both forms that occur (letter `S`: processors with AVX-512, `H`: AVX2);
* for 32,549 tiles, where Newton's method in double arithmetic did not settle, with 60 decimal digits: the cubic through ten exact points and the inverse matrices, rounded at the end. `program/exact.py` does this in whole numbers with 240 binary places.

So `data/tiles/<wall>.xz` (87 MB in all, one line a file) keeps for a tile only: its box; the solution at its centre, as a small difference to what a few Newton steps find from the cubic model of a tile next to it; the radii; and the numbers that differ in the last place (1.02 million of 487 million). That is some 75 bytes in place of 12,000. The form of a line stands at the head of `program/tiles.py`, which also has the way back from a text to a line. `data/sums.tsv.xz` has the SHA-256 of every text.

The cells were cut into tiles by a search that is not part of this folder. Nothing depends on it: Lean checks every tile, and the trees say that nothing is missing.

## Same bytes

All 1,484 files were written by this folder and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. The texts have no comments.

## Compiling

`lean --threads=1 -DElab.async=false`. A file reads nothing but its imported modules and starts no program. One tile takes Lean some 4 to 5 seconds.
