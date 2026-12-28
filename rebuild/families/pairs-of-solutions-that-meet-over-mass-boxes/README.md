# Pairs of solutions that meet, over boxes of two masses

This folder writes 39,535 Lean files, 6.1 GB: 36,397 lists of boxes `C143FoldHCZ..`, `C143FoldHP..`, `C143FoldHC12X..`, `C143FoldHR45..` and 3,138 blocks `C143FoldHBlk..`. They belong to input 20.

## What the files say

The system is `P_F6` in the library: six equations for six complex numbers `z`, with two masses `m2`, `m3` as real parameters. Along certain curves in the plane of the masses (`A`, `B`, `E`, `F`)
two of its solutions meet; near such a curve they are followed together. In the coordinates `y` of chart 7 (`zOfCh7`) the two are `X + s V` and `X - s V` with `s^2 = w`, and `X`, `w` and
the five free numbers of `V` (`V2 = 1`) are smooth functions of the masses also where the two solutions meet (`w = 0`).

**A list of boxes** (36,397 files, 480,320 boxes, up to 16 a file). A box is `|m2 - m2c| <= h2`, `|m3 - m3c| <= h3`, all numbers in units of 2^-60. For each box the file holds twelve polynomials
of degree two for `X, w, V`, twelve radii, and an approximate inverse of a 12 x 12 matrix, and Lean computes (`checkFoldBox7`):

* over the whole box there is exactly one pair within the radii of the polynomials (`checkFoldPairKraw`, a contraction in twelve numbers);
* a determinant that would have to vanish for a central configuration does not vanish for either of the two (`checkFoldKillPair7c`).

**A block** (3,138 files) puts up to about 150 such boxes together, those of one curve or of two (`msE`, `msF`, `msB`). Its statement is `four : Four (pcSet pcs) V`: over the pieces `pcs` of the plane
the set `V` of all these tubes is closed and holds finitely many solutions over each point; a solution stays in it while the masses move inside of the pieces; and every solution in it at which a
certain polynomial in the masses and the coordinates (`satV2 S_F6`) is not zero is excluded (`KillPred`: the determinant above is not zero, or the square of a mass that it would give is not a
positive real number, or two of its coordinates are real, a case treated elsewhere). For that, two boxes that have a point in
common must hold the same pair. The file shows it at one point for each two boxes: a certificate `cp_<k>` says that at this point there is exactly one pair within very small radii, and
Lean computes that it lies inside of both tubes (`seedOK`). Where two boxes only touch in a corner, a third box between them does it (`ViaRec`).

Every check is computed in Lean's kernel (`by decide +kernel`). A wrong number would make Lean refuse the file, so nothing in this program has to be believed.

## How to call it

```
bash make.sh C143FoldHCZ2E2L2b0108x0x1M0 OUT      # one file, some ten seconds, nearly all for the compiler
bash make.sh C143FoldHBlkE14C1400518 OUT
LANES=8 bash make.sh all OUT                       # all files, 6.1 GB, about 40 minutes of one processor in all
LANES=8 bash make.sh all OUT C143FoldHBlk          # those whose names begin so
bash make.sh list FILE OUT                         # the modules named in FILE
LANES=8 bash make.sh sums OUT                      # no texts, only their SHA-256
```

It needs Python 3 (3.8 or later) with its standard library and a C compiler (`cc`, `gcc` or `clang`, or the one named in the variable `CC`). It reads nothing outside this folder. Every text is
compared with its published SHA-256; the end code is 3 if one differs.

## How it works

**The boxes** (`program/boxes.py`, `program/fold.c`). Stored are 149,078 cells in the plane of the masses, 6,309 start pairs, how the cells were halved, and the twelve radii of each box. The program starts
at the pair that belongs to the cell, follows it to the middle of the box and to 25 points of the box by Newton's method, fits the twelve polynomials to them by least squares, and inverts the
matrix in the middle. This is the search as it was run; only the radii, which come out of a separate run of bounds in Lean, are stored and not computed again.

The last digits of such numbers hang on the order of every single sum. So the steps of the libraries that were used then (NumPy with OpenBLAS and LAPACK, the power function of the GNU C library) are written out
one by one: `equations.c` (the equations), `power.h` (powers), `dsolve.c` (linear systems), `fit.c` with `fit_numbers.h` (least squares, the inverse). Every step is one
addition, product, quotient or fused product of doubles, so the digits hang neither on the processor nor on a library, as long as the compiler keeps to the order of the steps (`-ffp-contract=off`). 476,301 boxes were computed on processors without AVX-512 and 3,877 on processors with it; the libraries go two ways there, and
the program goes both. For ten files (142 boxes, `C12XB`, `R45BB`) the start pairs are not at hand; their numbers are stored.

**The blocks** (`program/blocks.py`, `program/exact.c`, `program/chart.c`). Stored are the boxes and the pieces of each block. At which points certificates are made, and which boxes each of them serves, follows from the places of
the boxes by the rules at the head of `blocks.py`. A certificate is computed with whole numbers of 256 bits, so its numbers are the exact ones, rounded to 2^-60.

Data: `data/bands/` (cells and files of each band), `data/radii/`, `data/seeds.xz` (start pairs), `data/given.xz` (the ten files), `data/blocks.xz`, `data/one_number.tsv`, `data/new_sums.tsv.xz`.

One number of some 36 million in the certificates of the blocks is stored: in `C143FoldHBlkE14C1400518` the exact value lies 2 * 10^-7 above the middle between two whole numbers, and the first computation, with
fewer digits, rounded it the other way (`data/one_number.tsv`).

## Same texts

All 39,535 files were written by this folder and compared, with `fold.c` compiled by the gcc 14.2 of Debian 13: every one has the published SHA-256. That run took 2,100
seconds of one processor in all; each process holds some 300 MB. Under a bare Debian 13 with its own Python 3.13.5 and compiler, 137 texts drawn from all 36 kinds of names came out right. One bit changed in a radius
changes exactly one text, and the program ends with code 3.

## Neutral head

The comment above the name space of each text was written anew for this release, with the same number of lines; it named the program that wrote the text and its lists. Everything else is as it was
compiled, and the compiled files do not hold such a comment. `data/new_sums.tsv.xz` gives for each module the SHA-256 of the text that was compiled and of the text as this folder writes it.
Tested for all 39,535: with the old comment put back each text has the SHA-256 of the text that was compiled.

## Foreign parts

`program/power.h` follows files of the GNU C Library and is under the LGPL, version 2.1 or later: `program/LICENSE_LGPL.txt`. `dsolve.c` and `fit.c` were written for this folder, but their operations stand in the order of
OpenBLAS and LAPACK; the notices of both are in `program/NOTICES.txt`.

## Compiling

Lean 4.35.0. A list of boxes imports `C143FoldHPackDef7V1` of the library and nothing else; a block imports `C143FoldHBlock7V3`, `V4` or `V5`, `C143FoldHConsumer7V1` and the lists that hold its boxes. They read no data file and start no program.
The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark.
