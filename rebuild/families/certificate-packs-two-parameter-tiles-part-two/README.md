# Certificate packs on tiles of two parameters, second part

This folder writes the 2,091 Lean files of the package `KCPOE1` that go out: 1,686 certificate packs `KCPOE1.Prod.<name>` and 405 link files `KCPOE1.LinkNS.<name>`. They are used in input 3 (108 of them in input 2). The program is the one of the folder `certificate-packs-two-parameter-tiles`, which writes the package `KCPP`; here it has tables of its own.

## What the files say

A **certificate** follows one solution of six polynomial equations in six complex unknowns over a rectangle of the two parameters `rho2`, `rho3` (two mass ratios): it gives a tube, a linear function of the parameters with twelve radii, in which exactly this solution lies. For later steps these tubes are too wide.

A **pack** holds some certificates, its parents, and small tiles of their rectangles (66,621 tiles in all). On each tile it has a polynomial centre of degree 2 for every unknown and new radii, much smaller than those of the parent.

| theorem | content |
|---|---|
| `c<i> : recOK3 .. Ps (Ds.getD i 0) = true` (also `recOK`, `recOK2`) | the test of tile `i`, computed in Lean's kernel, and the narrow tube lies inside the parent's |
| `cov<p> : coverOK .. = true` | the tiles of parent `p` cover its rectangle |
| `tight<p>` | for every certificate with the data of parent `p` that holds: every point of its rectangle lies in one of these tiles, and there the solution lies in the narrow tube |

A **link file** applies this to a named certificate of another package: `tl<n>` and `tlAll<n>` say the same as `tight<p>` for it, `ds<n>` is the list of its tiles.

`Ps` (parents) and `Ds` (tiles) are lists of long numbers. One number of `Ds` packs 521 whole numbers in fields of fixed width: parent, tile, 72 coefficients, 12 radii and 432 entries of three matrices for the test. Nothing in them has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh KCPOE1.Prod.fcc2_w2_k25 OUT                            # one file
python3 program/write_all.py data OUT 16 'KCPOE1\.Prod\.c61_.*'     # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                              # writes no text, only compares all 2,091 SHA-256 sums
```

It needs Python 3 and the program `zstd`, no further package. `PYTHON=/path/of/python3 bash make.sh ..` takes another Python. A pack takes some tenths of a second to a second on one processor. This holds for Python 3.13 and later, which has the fused multiplication `math.fma`; an older Python computes the same by exact fractions and needs many times longer. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

**Computed** by `program/records.py`: the root of the six equations at the centre of a tile (Newton's method in whole numbers with 200 binary places, started from the parent's solution), the 72 coefficients of its Taylor polynomial of degree 2, rounded to units of 2^-80, and the 432 matrix entries: an approximate inverse of the derivative and its slopes in the two parameters. They are more than nine tenths of each pack.

**Stored** in `data/`: the parents (rectangle, root, slopes, radii), for every tile its rectangle, its 12 radii and one sign that tells how the matrices were computed, and the rest of the text without the long numbers. The link files are stored whole. `program/tables.py` explains the form of the tables, `program/make_tables.py` is the program that read them out of the finished files. The search that chose the tiles and radii is not part of this folder.

In 503 files (`names/changed-heads.txt`) names were taken out of stored comments: in the 496 packs out of the head, in the 7 links `KCPOE1.LinkNS.v25r_w2_c0` to `c6` out of the head and out of the comment line above each theorem. Nothing but comments was changed. `data/new_sums.tsv` has for each of them the published sum and the sum of the text as it is written here.

## Same bytes

All 2,091 texts were written with this folder and compared: 1,588 have the SHA-256 of the list of the Lean sources, the 503 with a changed head the one in `data/new_sums.tsv`. The table maker had put each text together again before it kept a line.

The heads name, by short words, the programs that wrote the files first and their tables. These words have no other meaning.

## Versions

One thing asks for a processor with AVX2 and fused multiplication (most since about 2013): the powers of the two parameters are those of the C library, and without these instructions a few of them have another last digit. Then 134 of the 2,091 files come out with another sum, and the program says so. Nothing else depends on the machine.

## Compiling

Lean reads nothing but the imported modules while it compiles such a file.
