# Certificate packs on tiles of two parameters

This folder writes all 46,456 Lean files of the package `KCPP`: 32,538 certificate packs `KCPP.Prod.<name>` and 13,918 link files `KCPP.Link<kind>.<name>`. They are used in input 3.

## What the files say

A **certificate** (packages `TM2GK`, `TM2GKH`) follows one solution of six polynomial equations in six complex unknowns over a rectangle of the two parameters `rho2`, `rho3` (two mass ratios): it gives a tube, a linear function of the parameters with twelve radii, in which exactly this solution lies. For later steps these tubes are too wide.

A **pack** `KCPP.Prod.<name>` holds some certificates, its parents, and about 100 small tiles of their rectangles. On each tile it has a polynomial centre of degree 2 for every unknown and new radii, much smaller than those of the parent.

| theorem | content |
|---|---|
| `c<i> : recOK .. Ps (Ds.getD i 0) = true` (also `recOK2`, `recOK3`) | the test of tile `i`, computed in Lean's kernel: a Krawczyk test with Taylor models of order 3, and the narrow tube lies inside the parent's |
| `all_ok` | the tests of all tiles together |
| `cov<p> : coverOK .. = true` | the tiles of parent `p` cover its rectangle |
| `tight<p>` | for every certificate with the data of parent `p` that holds: every point of its rectangle lies in one of these tiles, and there the solution lies in the narrow tube |

A **link file** `KCPP.Link<kind>.<name>` applies this to a named certificate: `tl<n>` and `tlAll<n>` say the same as `tight<p>` for it, `ds<n>` is the list of its tiles, sometimes put together from several packs, with `cov<n>` for the covering.

`Ps` (parents) and `Ds` (tiles) are lists of long numbers. One number of `Ds` packs 521 whole numbers in fields of fixed width: parent, tile, 72 coefficients, 12 radii (89 fields of 104 or 112 bits) and 432 entries of three matrices for the Krawczyk test (56, 80, 112 or 128 bits). Nothing in them has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh KCPP.Prod.c0_3_b0_s2t1_k0 OUT                          # one file
python3 program/write_all.py data OUT 16 'KCPP\.Prod\.c0_10_.*'     # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                              # writes no text, only compares all 46,456 SHA-256 sums
```

It needs Python 3 and the program `zstd`, no further package. `PYTHON=/path/of/python3 bash make.sh ..` takes another Python. A pack takes 2 to 4 seconds on one processor (about .013 seconds a tile), a link file less than one second. This holds for Python 3.13 and later, which has the fused multiplication `math.fma`; an older Python computes the same by exact fractions and needs many times longer.

`make.sh` reads nothing outside this folder.

## What is computed and what is stored

**Computed** by `program/records.py`: the root of the six equations at the centre of a tile (Newton's method in whole numbers with 200 binary places, started from the parent's solution), the 72 coefficients of its Taylor polynomial of degree 2, rounded to units of 2^-80, and the 432 matrix entries: an approximate inverse of the derivative and its slopes in the two parameters. They are more than nine tenths of each file.

**Stored** in `data/`: the parents (rectangle, root, slopes, radii), for every tile its rectangle, its 12 radii and one sign that tells how the matrices were computed, and the rest of the text without the long numbers. The link files are stored whole. `program/tables.py` explains the form of the tables, `program/make_tables.py` is the program that read them out of the finished files. The search that chose the tiles and radii is not part of this folder.

## Same bytes

All 46,456 files were written again with this program from the tables in `data/` and compared with the published list of SHA-256 sums of the Lean texts: every file is the same.

In 7,115 of them a head comment named the computer on which a list of tiles was made, as a part of a file name. These files get a neutral head: in its place this folder writes `m1`, `m2` or `m3`. In 143 others a head comment named a file that lies nowhere outside; it says `a list of tight records` now. These comments are the only difference to the texts that were compiled; the number of lines is the same. `data/new_sums.tsv` has both sums of these files, and `data/index.tsv.zst` the sum of the text that the program writes.

With the one exception under "Versions", nothing here depends on the processor, on settings or on installed packages:

* The coefficients are whole numbers from a calculation with 200 binary places, of which 80 are kept.
* The matrices are double-precision numbers, and many packs of the third kind (`recOK3`) keep all their digits, the others are rounded to multiples of 2^-40. They were computed with numpy, whose matrix library (OpenBLAS) takes other routines on processors with AVX-512 than on those without; both kinds were used. `program/small_inverse.py` writes the inverse and the products out in single operations, in both forms, so every machine gives the same digits. The sign of a tile in the tables says which form: `a` with AVX-512, `c` without.
* `program/equations.py` holds the derivatives with their terms in a fixed order. The order is part of the data. So is the rule that products and powers of the two parameters alone are taken in double precision (class `Rho` in `program/records.py`).

## Versions

One thing asks for a processor with AVX2 and fused multiplication (most since about 2013): the powers of the two parameters are those of the C library, and without these instructions a few of them have another last digit. Of 3,000 files drawn by lot 220 come out with another sum then, all of them certificate packs, and the program says so each time.

The program was tested on Linux with Python 3.13 and 3.14.

`program/write_text.py` compares every text with its SHA-256 in `data/index.tsv.zst` and stops with a message when another text comes out.

The heads of the files name the programs that wrote them first and their maker by short names. These names have no other meaning.
