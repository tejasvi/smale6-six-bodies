# Certificate packs on tiles of two parameters, third part

This folder writes the 1,174 Lean files of the package `FOF1K`, all of them certificate packs. They are used in input 3. The program is the one of the folder `certificate-packs-two-parameter-tiles`, which writes the package `KCPP`; here it has tables of its own.

## What the files say

A **certificate** follows one solution of six polynomial equations in six complex unknowns over a rectangle of the two parameters `rho2`, `rho3` (two mass ratios): it gives a tube, a linear function of the parameters with twelve radii, in which exactly this solution lies. For later steps these tubes are too wide.

A **pack** holds some certificates, its parents (22,220 in all), and small tiles of their rectangles (27,581 tiles in all). On each tile it has a polynomial centre of degree 2 for every unknown and new radii, much smaller than those of the parent.

| theorem | content |
|---|---|
| `c<i> : recOK3 .. Ps (Ds.getD i 0) = true` | the test of tile `i`, computed in Lean's kernel, and the narrow tube lies inside the parent's |
| `cov<p> : coverOK .. = true` | the tiles of parent `p` cover its rectangle |
| `tight<p>` | for every certificate with the data of parent `p` that holds: every point of its rectangle lies in one of these tiles, and there the solution lies in the narrow tube |

`Ps` (parents) and `Ds` (tiles) are lists of long numbers. One number of `Ds` packs 521 whole numbers in fields of fixed width: parent, tile, 72 coefficients, 12 radii and 432 entries of three matrices for the test. Nothing in them has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh FOF1K.ProdR.C8604_w2_k0 OUT                            # one file
python3 program/write_all.py data OUT 16 'FOF1K\.ProdR\.A.*'         # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                              # writes no text, only compares all 1,174 SHA-256 sums
```

It needs Python 3 and the program `zstd`, no further package. `PYTHON=/path/of/python3 bash make.sh ..` takes another Python. A pack takes less than half a second on one processor; all of them (.54 GB of text) take 17 seconds with 32 processes, seven minutes with one. This holds for Python 3.13 and later, which has the fused multiplication `math.fma`; an older Python computes the same by exact fractions and needs many times longer. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

**Computed** by `program/records.py`: the root of the six equations at the centre of a tile (Newton's method in whole numbers with 200 binary places, started from the parent's solution), the 72 coefficients of its Taylor polynomial of degree 2, rounded to units of 2^-80, and the 432 matrix entries: an approximate inverse of the derivative and its slopes in the two parameters. They are more than nine tenths of each pack.

**Stored** in `data/`: the parents (rectangle, root, slopes, radii), for every tile its rectangle, its 12 radii and one sign that tells how the matrices were computed, and the rest of the text without the long numbers. `program/tables.py` explains the form of the tables, `program/make_tables.py` is the program that read them out of the finished files. The search that chose the tiles and radii is not part of this folder.

## Same bytes

All 1,174 texts were written with this folder and compared: every one has the SHA-256 of the list of the Lean sources. The table maker had put each text together again before it kept a line.

With the one exception under "Versions", nothing here depends on the processor, on settings or on installed packages: the matrices, first computed with numpy, are written out in single operations (`program/small_inverse.py`), in the two forms that numpy's matrix library has for processors with and without AVX-512. The sign of a tile says which form: `a` with, `c` without.

## Versions

One thing asks for a processor with AVX2 and fused multiplication (most since about 2013): the powers of the two parameters are those of the C library, and without these instructions a few of them have another last digit. 91 of the 1,174 files come out with another sum then, and the program says so each time.

The heads name, by short words, the programs that wrote the files first and their makers. These words have no other meaning.
