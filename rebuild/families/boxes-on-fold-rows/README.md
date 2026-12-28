# Boxes without a needed root on the fold rows

This folder writes 983,047 Lean files: the modules `FPK.D.*`, `FPK.P.*`, `FPK.R.*` and `FPK.C.*` (all but `FPK.C.R986400`). They are used in input 3, below the file `X12HD.Dg39_3a521155`.

## What the files say

A *fold row* is a cell in three real parameters. Over this cell a polynomial system has finitely many roots, and other files enclose each of them: a certificate (modules `FLW494.KS.*` for a single root, `FLW494.K.*` for two roots close to each other) gives polynomials in the three parameters and radii, and Lean's kernel has checked that a root lies within the radii.

Here it is shown that most of these roots are not needed. The box of a certificate is halved again and again, and on each small box an exact calculation with integers finds one of three things: the box lies outside of the cell; or the root is *dead* there (`RCLOC.BlockDead`: with the relations of the problem, the quotient m5/m1 of two masses is not a positive real number); or it lies in the *size set* (`F2HD.SizeSet`: bounds on the sizes hold, by which other files exclude it). Lean's kernel repeats this calculation (`by decide +kernel`). *Excluded* means on this page: dead or in the size set.

| files | number | content |
|---|---|---|
| `FPK.D.R<row>.M<j>` | 923,957 | up to 24 certificates: the polynomials of degree 4 of the unknowns (printed as packed numbers), the tree of small boxes, one theorem `k0`, `k1`, .. for each certificate. A check with many boxes stands in parts, each part its own theorem |
| `FPK.P.R<row>_<n>` | 56,619 | all roots of one tile of the row, put together from the theorems of the light files (`tileK`): each root set of the tile, and its mirror image, is excluded, but for sets that stay in a list `op` |
| `FPK.R.R<row>`, `FPK.R.R<row>_g<n>` | 1,718 | the same for all tiles of a row, or of one group of its tiles (`kill`) |
| `FPK.C.R<row>` | 753 | the cell of the row, six integers |

The theorems of `P` and `R` hold for every part of the cell. They have one premise, `hBr`: at each of its points every one of the four branches holds a root of a quartic equation. The files that use a row bring it.

## How to call it

```
bash make.sh FPK.D.R700800.M12 OUT      # one file, written to OUT/FPK/D/R700800/M12.lean
bash make.sh FPK.D.R700800 OUT          # all light files of one row
```

It needs Python 3.8 or later without further packages, and the program `zstd`. One light file takes a tenth of a second to a few seconds.

**It reads the finished Lean texts of other files.** A light file needs the texts of the certificates that it names (`FLW494.KS.*`, `FLW494.K.*`), a file `FPK.P` the text of its tile (`E1FR.F2.PT.R<row>_<n>`), a file `FPK.R` the text of its row (`E1FR.F2.Row.R<row>`). They are looked for in `OUT` first and then in `data/given`, where those for the samples lie. If one is missing, the program ends and prints the missing names. `INPUTS.tsv` says which folders give them: the files `E1FR` lie in `fold-rows-and-closings-as-texts`, the files `FLW494` come from `root-certificates-in-three-parameters`.

## What is computed and what is data

The polynomials and the trees are computed anew each time, from the certificate and the cell alone. The only data are

* `data/rows/<row>.tsv.zst`, one table for each of the 755 fold rows, 14 MB in all: the cell, and for each light file the certificates that it holds, in their order, and whether large checks are cut in parts;
* `data/light-rows.tsv` and `data/grouped-rows.tsv`: a few rows whose light files have another row name, or whose groups are written in a second form.

`program/forms.py` is the calculation on a small box: numbers with an error bound, integers only, step by step the same as the Lean functions that the kernel runs. `program/light.py` makes polynomials, trees and light files, `program/parts.py` the files `FPK.P` and `FPK.R`, `program/certs.py` reads a certificate out of its Lean text. The only place with floating point numbers is the choice of the side to be halved; Python rounds these quotients in the same way on every machine.

## Same bytes

All 983,047 files were written with this program and compared with the published list of SHA-256 sums of the Lean texts: every one is the same.

A changed number in a certificate is noticed: with the last digit of one coefficient or of one radius changed, the file written here is another one.

The heads of the files name the programs that wrote them first, with the short name of their maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file; for the same reason they stand in `program/light.py` and `program/parts.py`.

## Compiling

`lean --threads=1 -DElab.async=false`, with an unlimited stack for the larger files.
