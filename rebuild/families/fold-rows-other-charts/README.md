# Fold rows: roots in other charts, and the closing of open lists

This folder writes 24,679 Lean files: all modules whose names begin with `FPK.` and that the folder `boxes-on-fold-rows` does not write. They are used in input 3, below the file `X12HD.Dg39_3a521155`. The page of that folder explains what a fold row is, how a root is excluded on small boxes, and what *excluded* means (dead, or in the size set).

## What the files say

| files | number | content |
|---|---|---|
| `FPK.E.R<row>.M<j>` | 18,409 | up to 24 certificates of single roots. The certificates are of another kind than in `FPK.D` and stand in one of three charts: a regular one, one for a small outer mass, one for a large outer mass. The root of each certificate is excluded on a tree of small boxes, checked in Lean's kernel |
| `FPK.X.R<row>` | 371 | the 120 single roots of a fold row, put together from the light files; boxes that are not excluded stay in a list |
| `FPK.YD`, `FPK.YK`, `FPK.YR` | 3,515 | the boxes of such a list with smaller sets for their roots (`FSet`): the numbers of these sets (`YD`), the checks that the roots of the certificates lie in them (`YK`), and the fold row with these sets in its list (`YR`) |
| `FPK.ZK`, `FPK.ZR` | 843 | the same for what was still open after that |
| `FPK.F6R`, `F6S`, `F6Y`, `F6Z` | 787 | the four roots 116 to 119 of a row, whose outer mass is real: the sets that the row left open for them lie in a set that is treated elsewhere (`C14HD.GSet U0AN.G.EnPtH`). In 14 of these files some sets are left over, in a list `rest` |
| `FPK.KB`, `KC`, `KD`, `KM`, `KR` | 730 | the lists that the files `FPK.R` left open are closed: every set of the list, and so every root set of the row, lies in the set of all points that are dealt with (`HDFIN.KW`; theorems `closed`, `all`). Premises: `hBr` as for the rows, and `hEq`: the solutions of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove both, and they are put in higher up |
| `FPK.C.R986400` | 1 | one fold row in the common form of the joins |
| `FPK.<name>` | 23 | definitions and general theorems, written by hand |

## How to call it

```
bash make.sh FPK.E.R500833.M17 OUT
bash make.sh FPK.KC.R700800 OUT
```

It needs Python 3.8 or later without further packages, and the program `zstd`.

**The files `FPK.E` are computed from the finished Lean texts of the certificates that they name** (`A2FL2.T0B.*`, `A2FL2.T0X.*`, `WT1LB.TL.*`, `WT1LB.T0L.*`). They are looked for in `OUT` first and then in `data/given`, where those for the samples lie. A missing text is named. The texts of `A2FL2` (4,348 files) come from the folder `fold-rows-leaves-and-separations`, those of `WT1LB` (1,437 files) from the folder `rows-of-single-roots`; `INPUTS.tsv` and the two lists in `names/` say which. Only the numbers of the certificates are read; the comment at the head of such a text, which the release prints in a shorter form, has no influence.

## What is computed and what is data

For `FPK.E` the polynomials and the trees are computed anew, with whole numbers (`program/leaf.py`, `program/forms.py`, `program/certs.py`). The data are one table, `data/leaf-files.tsv.zst`: for each file its fold row and the certificates that it holds. The only place with floating point numbers is the choice of the side to be halved; Python rounds these quotients in the same way on every machine.

All other files are written from templates and tables in `data/short/` by `program/fill.py`, which explains their form at its beginning.

## Same bytes

All 24,679 files were written with these programs from these data and compared with the published list of SHA-256 sums of the Lean texts: every one is the same.

The heads of the files name the programs that wrote them first, with the short name of their maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file; for the same reason they stand in `program/leaf.py`.

## Compiling

`lean --threads=1 -DElab.async=false`, with an unlimited stack for the larger files.
