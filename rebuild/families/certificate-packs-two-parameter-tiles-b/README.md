# Certificate packs on tiles of two parameters, second package

This folder writes all 1,607 Lean files of the package `KCPH1`: 1,158 certificate packs `KCPH1.Prod.<name>`, 448 link files `KCPH1.LinkNS.<name>` and `KCPH1.LinkU.<name>`, and `KCPH1.Pack3D3` with the definitions for centres of degree 3. They are used in input 3. The folder `certificate-packs-two-parameter-tiles` does the same for the package `KCPP`; the program here is the same with one addition, centres of degree 3.

1.94 GB of text come out of 7.5 MB of tables.

## What the files say

A **certificate** (packages `TM2GK`, `TM2GKH`) follows one solution of six polynomial equations in six complex unknowns over a rectangle of the two parameters `rho2`, `rho3` (two mass ratios): it gives a tube, a linear function of the parameters with twelve radii, in which exactly this solution lies. For later steps these tubes are too wide.

A **pack** `KCPH1.Prod.<name>` holds some certificates, its parents, and up to 1,132 small tiles of their rectangles. On each tile it has a polynomial centre for every unknown (degree 2, in 34 files degree 3) and new radii, much smaller than those of the parent. `c<i>` is the test of tile `i`, computed in Lean's kernel; `cov<p>` says that the tiles of parent `p` cover its rectangle; `tight<p>`: for every certificate with the data of parent `p` that holds, every point of its rectangle lies in one of these tiles, and there the solution lies in the narrow tube.

A **link file** applies this to named certificates, sometimes with tiles from several packs.

`Ps` (parents) and `Ds` (tiles) are lists of long numbers. One number of `Ds` packs 521 whole numbers (569 for degree 3) in fields of fixed width: parent, tile, coefficients of the centre, 12 radii and 432 entries of three matrices for the Krawczyk test. Nothing in them has to be believed: a wrong number would make Lean refuse the file.

## How to call it

    bash make.sh KCPH1.Prod.c26_28_b2_d5t2_k0 OUT                       one file
    python3 program/write_all.py data OUT 16 'KCPH1\.Prod\.c26_.*'      all files whose name fits, 16 processes
    python3 program/write_all.py data - 16                              writes no text, only compares all 1,607 SHA-256 sums

It needs Python 3 and the program `zstd`, no further package. A pack takes some .013 seconds a tile, a link file less than one second. This holds for Python 3.13 and later, which has the fused multiplication `math.fma`; an older Python computes the same by exact fractions and needs several times longer. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

**Computed** by `program/records.py`: the root of the six equations at the centre of a tile (Newton's method in whole numbers with 200 binary places, started from the parent's solution), the coefficients of its Taylor polynomial, rounded to units of 2^-80, and the 432 matrix entries: an approximate inverse of the derivative and its slopes in the two parameters.

**Stored** in `data/`: the parents (rectangle, root, slopes, radii), for every tile its rectangle, its 12 radii and one sign that tells how the matrices were computed, and the rest of the text without the long numbers. The link files and `KCPH1.Pack3D3` are stored whole. `program/tables.py` explains the form of the tables, `program/make_tables.py` is the program that read them out of the finished files. The search that chose the tiles and radii is not part of this folder.

## Same bytes

All 1,607 files were written again with this program from the tables in `data/`, and the SHA-256 of every written text was held against the list of the Lean texts: every file is the same.

The matrices are double-precision numbers that were computed with numpy. Its matrix library (OpenBLAS) takes other routines on processors with AVX-512 than on those without; both kinds were used. `program/small_inverse.py` writes the inverse and the products out in single operations, in both forms, so every machine gives the same digits. The sign of a tile in the tables says which form: `a` with AVX-512, `c` without. `program/equations.py` holds the derivatives with their terms in a fixed order; the order is part of the data.

`program/write_text.py` compares every text with its SHA-256 in `data/index.tsv.zst` and stops with a message when another text comes out.

## Versions

One thing asks for a processor with AVX2 and fused multiplication (most since about 2013): the powers of the two parameters are those of the C library, and without these instructions a few of them have another last digit. Then 109 of the 1,607 files come out with another sum, and the program says so.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles these texts. The heads of the files name the programs that wrote them first and their makers by short names. These names have no other meaning.
