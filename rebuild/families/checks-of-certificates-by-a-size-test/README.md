# Checks of certificates by a size test, written from the certificates

This folder writes 23,682 Lean files: all modules `TXR..` but six that belong to the library (18,335), and `RTKC.AG`, `RTKC.ND`, `RTKC.NS` (5,347), which hold the same kind of checks. They are used in input 3.

## What a file says

A certificate is a box in three real parameters together with an enclosure, in whole numbers, of one class of solutions of the equations over that box. The certificates themselves stand in other packages (`FLW494.KX`, `FLW494.KS`, `FLW494.K`); a file of this folder imports them. For each of its certificates it holds the polynomials of the unknowns with their error bounds (`p<n>`, packed whole numbers), a tree of smaller boxes, and one theorem: the check of the certificate, a computation in whole numbers, ends with `true`. The check compares the polynomials with the certificate and tests the size inequality on every leaf of the tree.

What a passed check means is proved once, in `TXR.KXV`, `TXR.KPV` and `TXR.NrV`: it gives `InKW` for the set of the certificate. `InKW p S` says that the set `S` and its sign partner lie in `HDFIN.KW p`, the set of the blocks at which every end of the class `p` with `r_K` in [1/20, 1] is excluded. The files that use this folder (`FPK.KM`, `FPK.KD`, `RTHD1`) apply these theorems. `MAP.tsv` lists the kinds of files.

## How to call it

```
bash make.sh TXR.FX.R930003.M100 OUT      # one text, one to three seconds
bash make.sh all OUT                      # every text whose certificates are there; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.8 or later without further packages, and the program `zstd`. THE TEXTS OF THE CERTIFICATES HAVE TO BE THERE FIRST: `OUT/FLW494/KX/<name>/M<k>.lean` and so on, 63,351 files that the folder `root-certificates-in-three-parameters` writes (`INPUTS.tsv`, names in `names/certificates.txt.zst`); the program says the name of a missing one. For the samples they are in `data/sources`.

## What the program does

The polynomials are computed from the numbers of the certificate (centre, half widths, radii, coefficients) by whole-number arithmetic with Taylor models: `program/taylor.py`, `core.py`, `check.py`, `forms.py`, the same code as in the folder that writes the kills over certified boxes. Everything else of a text, that is the names, the trees and the theorems, stands in `data/frames`: 34 packed blocks of texts in which a line `@@p<n> <certificate> <number> <unknowns>` marks the place of the polynomials; `data/blocks.tsv` names the first text of each block. The trees were searched by a program in floating point and tested with whole numbers before they were written; that search is not needed here.

The program uses whole numbers only, so it gives the same bytes on every machine. ALL 23,682 texts were written with it and compared with the SHA-256 of the list: all the same.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The option field of the map has a question mark where the command line of the run is not certain. While Lean compiles such a file it reads no data file and starts no program.
