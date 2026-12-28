# Rows of single roots

This folder writes 5,096 Lean files: all modules whose names begin with `WT1LB.`. They are used in input 3, below the file `X12HD.Dg39_3a521155`, by way of the files `FPK.E`, `FPK.X` and `FPK.YR` of the folder `fold-rows-other-charts`.

## What the files say

A *fold row* is a cell in three real parameters. For each cell of this folder the equations have 120 roots that belong together (lifts). The files show that each of them exists at every point of the cell and where it lies, and that no two of them give the same solution. A small window of sizes (`Res2L`) is left out; other files treat it.

| files | number | content |
|---|---|---|
| `WT1LB.TL.R<row>.*`, `WT1LB.T0L.R<row>.*` | 1,734 | 75,547 certificates, up to 64 in a file. A certificate encloses one root over one box of the three parameters: centre and half widths of the box (`pc`, `h`), six polynomials of degree 5 (`X`), an approximate inverse of the matrix of derivatives (`Y`, degree 3), radii (`rR`, `rI`) and a rectangle for each of the six unknowns (`r0` to `r5`). Lean's kernel repeats the whole calculation (`c0_ok`, `c1_ok`, ..): at every point of the box there is a solution with each unknown in its rectangle |
| `WT1LB.PFC2.TR<row>G<g>`, `..D` (also `TS`, `TA`, `XS`) | 2,712 | `D` is the cell. `G` has ten roots: each exists at every point of the cell (outside of `Res2L`) and lies in the set that its certificates describe (`s_k0`, `s_k1`, ..). `TA` and `XS` have all 120 in one file |
| `WT1LB.PFC2.TRH<row>`, `..L`, `..U<n>` (also `TSH`, `TAH`, `XH`, `XHP`) | 647 | two different ones of the 120 roots never give the same solution, also not up to a common change of sign (`hsep`) |
| `WT1LB.PFC2T0ResV1`, `PFC2TmlResV2`, `FQOkDV1` | 3 | definitions and general theorems, written by hand |

## How to call it

```
bash make.sh WT1LB.PFC2.TR500790D OUT      # one file, written to OUT/WT1LB/PFC2/TR500790D.lean
bash make.sh all OUT                       # all 5,096 files, 6.5 GB, on all processors
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder.

## What is data and what is computed

This program prints saved numbers; it is not the search that found them. The search used floating point numbers. Lean checks every certificate again, and a wrong one would be refused.

A certificate writes a polynomial as one long whole number: its coefficients stand in fields of 128 binary digits, each moved up by 2^127. Each coefficient is a floating point number with at most 53 binary digits, so eight bytes hold it. `program/fields.py` takes these whole numbers apart and puts them together again; the bytes are written as hexadecimal digits, and the rest of a text is kept as it is. `data/certificates-1.zst` (0.91 GB) holds all texts in this form, one packed piece (a zstd frame) for each file, one after the other in the order of the names, and `data/index.tsv.zst` says for each file where its piece lies and what the SHA-256 sum of its text is. `program/make.py` puts the text together and compares the sum.

## Same bytes

All 5,096 files were written with this program and compared with their sums. 3,361 have the sum of the published list, byte for byte. In 1,734 others (the certificate files) **the stored head is changed (neutral head)**: the first writer had put the places of its input files into the head comment. This one line is replaced by the same line without them, for example

```
/-! k2hyb_light_v1.py (kit W 160): hybrid K = 1 / K = 2 LIGHT module, 25 certs (Tml2), rectangles at 2^-40. -/
```

With the old line in its place each of these texts had the sum of the list, too. In one more file, `WT1LB.PFC2TmlResV2`, a remark in brackets in the head is left out, which named a working note; the library part of this release holds the same text of this file. `data/new_sums.tsv` has both sums of each of these 1,735 files. Lean keeps such a head inside the compiled file, so these compiled files have other sums than the published ones; definitions, statements and proofs are the same.

The heads of the other files name the programs that wrote them first, with the short name of their maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Lean 4.35.0 with the Mathlib of this release. Option of the command line: `-DElab.async=false`. Lean reads nothing but the imported files while it compiles such a file, and starts no program.
