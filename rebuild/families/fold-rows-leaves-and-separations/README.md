# Rows of the fold: certificates of the roots at the end t = 0, and that they are apart

8,771 modules of input 3 (names that begin with `A2FL2.`), written byte for byte out of tables. All of them stand below the file
`X12HD.Dg39_3a521155`. 21 more files of the package were written by hand; they belong into the library (`names/shared.zst`) and are not made here.

## What the files say

A fold row is a cell in three real parameters. At one end of it (`t = 0`) the equations have, over the whole cell, 120 roots that belong
together (lifts).

| files | content |
|---|---|
| `A2FL2.T0B.L.*`, `A2FL2.T0X.XM*`, `XWM*` | up to 64 certificates. A certificate encloses one root over one box of the three parameters: centre and half widths of the box (`pc`, `h`), the six centre polynomials of degree 5 (`X`), an approximate inverse of the matrix of derivatives (`Y`, degree 3), radii (`rR`, `rI`) and a rectangle for each unknown (`r0` to `r5`). Lean's kernel repeats the whole calculation (`c0_ok`, `c1_ok`, ..) |
| `A2FL2.T0B.XS*`, `T0X.XS*` | one row: which certificates cover which lift |
| `XH*`, `XHP*` | that the roots of two lifts are different, also up to a change of sign |
| `XT*` | the same for rows with many certificates, cut into tiles |

## How to call it

```
bash make.sh A2FL2.T0B.XS706170 OUT      # one file, written to OUT/A2FL2/T0B/XS706170.lean
bash make.sh all OUT 8                   # all files with 8 processes
python3 -I -B program/write.py check - 8 # makes every text in memory and holds it against its sum (two minutes with 8 processes)
```

It needs Python 3.8 or later without further packages, and the program `zstd`. A large file takes half a second.

The program reads nothing from outside of this folder (`INPUTS.tsv`: none).

## What is data and what is computed

This program prints saved numbers; it is not the search that found them. The texts would take about 10 GB packed (a certificate file of 5.4 MB
packs to 2.2 MB), the tables take 3.6 GB.
The difference comes from one thing: the texts write the 56 (or 20) coefficients of a polynomial as one whole number, with a field of 128
binary digits for each and a shift of 2^127. Each coefficient is a floating point number with 53 binary digits. `program/fields.py` takes these whole
numbers apart into their coefficients and puts them together again; the rest of a text is kept as it is. The coefficients stand in the tables as
hexadecimal digits, so an unpacked table is plain text.

* `data/index.tsv.zst`: one line a module: name, table, place, length, SHA-256 of the text;
* `data/numbers-00.zst` (23 MB): the packed pieces of the 3,925 files without certificates, and of one certificate file as a sample; the folder runs with
  this table alone;
* `data/numbers-01.zst` to `-03.zst` (3.5 GB): the packed pieces of the other certificate files, one after the other, sorted by name. `DATA.tsv` has their
  sizes and SHA-256 sums.

## Same bytes

Every one of the 8,771 texts was written with this program and held against its sum. For 3,925 files the text is the one of the published list of
sources, byte for byte. In the other 4,846 files (the certificate files) **the stored head is changed (neutral head)**: the first writer had put the folders of its
input files into the head comment; this one line is replaced by the same line without them, for example
`/-! t0_light_v1.py (kit W 160): t -> 0 A-root LIGHT module, 64 certs (Hug2 Reg2 Sml2), rectangles at 2^-40. -/`.
With the old line in its place each of these texts had the sum of the list, too. `data/new_sums.tsv` lists these files: module, SHA-256
of the published text, SHA-256 of the text that is written here. Lean keeps such a head inside the compiled file, so the compiled files
have other sums than the published ones; statements and proofs are the same.

## Versions

Lean 4.35.0 with the Mathlib of this release. Lean reads nothing but the imported files while it compiles such a file, and starts no program.
