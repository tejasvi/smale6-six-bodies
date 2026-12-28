# Tiles of the first case of input 6 that lie beside an edge

This folder writes 60,488 Lean files again, all modules whose names begin with `W41E_` except three with definitions (`W41E_BallOpsV5`, `W41E_LayS192`, `W41E_V6Ops`), which stand in the library: 8.5 GB of text out of 3.9 MB of data.

## What the files say

The points of the first case of input 6 have two real parameters x and y, and t = 1/y. (The folder `case-one-tiles` holds the greater part of the tiles and says more about this case.) At x = -1 and at t = -1 the equations degenerate, and the tiles beside these two edges are treated here. A tile is a square with the half side 1/32. Its theorem `tile : BoxCovered1 chart c1 c2 (1/32) (1/32)`, for `chart` = XT or XY the pair (x, t) or (x, y), says: at every point of the first case with parameters in the square the homogeneous linear system `J7Inj` has only the trivial solution. It holds here because there is no such point. There are 37 tiles:

* 18 with x from -1 to -15/16 and t around c/32 for c = -29, -27, .., -5 and c = 5, 7, 9, 27, 29;
* 10 with x from -1 to -15/16 and y around c/32 for c = 11, 13, .., 29;
* 9 with t from -1 to -15/16 and x around c/32 for c = -27, -25, .., -11. Here two bodies change their roles: the same equations are read with y in place of x and 1/x in place of t.

Over a tile a further unknown s of the equations is any complex number. Five charts cover all its values: `F` (large s, coordinate 1/s), `M` (coordinate t s), `MS` (coordinates s and eps/s^3, where eps is the distance from the edge), `S` and `W` (coordinates divided by the cube root of eps). In each chart the three coordinates run over a few start boxes. A tree cuts such a box smaller and smaller, and at every end of the tree, a leaf, the kernel shows that the box has no solution. There are 3,764,421 leaves. For a leaf the equations have twelve versions, by the choice of cube roots and signs; all quantities are polynomials of degree 4 over the box with a bound for the rest, and for every version one test shows that it has no zero there or that no solution of the problem belongs to it.

| file | content |
|---|---|
| `W41E_<tile>_<chart>_<number>` (60,363 files) | trees over one or more start boxes, or over parts of them: `chq .. = true` (chart MS: `chk4`), computed by the kernel |
| `W41E_<tile>_Root` (39) | the start boxes put together: no solution over the tile (over a part of it for `tm75h`, `tm8h`, `yP29a`, `yP29b`) |
| `W41E_<tile>_Degen` (37) | the exceptional points, where the third power of one quotient of the unknowns is 1 |
| `W41E_<tile>_Tile` (37) | the theorem of the tile |
| twelve names without a tile | definitions and theorems that several tiles use |

## What the program does

A leaf says for its box the numbers that the test needs, square roots, cube roots and inverses at the middle of the box, rounded to 2^-26, and for each of the twelve versions the name of the test. **All this follows from the chart and the box**, so the leaves are not kept: `data/` holds the texts with a sign in the place of every leaf, and `program/leaves.py` computes the leaf again, with the same polynomials that the checker in Lean uses. The trees were found by a search, which is not part of this folder.

## How to call it

    bash make.sh W41E_tM11_S_1 OUT              # one file: OUT/W41E_tM11_S_1.lean
    python3 program/texts.py --all OUT 32       # all files, 32 at a time
    python3 program/texts.py --sums 32          # writes nothing, prints module and SHA-256 of every text

Most files have fewer than a hundred leaves; a leaf takes about .3 seconds. If the Python package gmpy2 is there, the program uses its whole numbers, and a leaf takes about .05 seconds; the results are the same. All files together took 50 processor hours with gmpy2. Needed: Python 3.8 or later and nothing else.

## Data

`data/<tile>.xz`: the texts of one tile, one behind the other, each after a line with its name, with the sign @ for every leaf. `data/common.xz`: the twelve files without a tile.

## Does it repeat to the byte

Yes. Every one of the 60,488 files was written by this program and has the listed SHA-256. The polynomials are computed with whole numbers. Ordinary double numbers give only the values that are rounded to 2^-26, and the roots among them are finished with whole numbers, so that the last digit of the C library does not matter. All 60,488 files were written with Python 3.13.5 and gmpy2 on AMD processors (Debian 13), 100 files of all charts, drawn by lot, also without gmpy2 on an Intel processor, and the files in `samples/` with Python 3.14.4 and a newer C library: always the same bytes. Processors of another kind than x86-64 were not tried.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules. One of them, `XYD_xM31_yP29_h5_333_F`, which the tile yP29 uses for a small box, belongs to another family.
