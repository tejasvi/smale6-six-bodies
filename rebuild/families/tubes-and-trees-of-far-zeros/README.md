# Tubes and trees of far zeros

This folder writes 244,678 Lean files: all modules whose names begin with `FARB1.`. They are used in input 33, below the file `D3ASM1.LastThmR23`.

## What the files say

A polynomial system with ten complex unknowns has a zero that depends on three real parameters. Far out, the zero is followed in a chart: each unknown is a product of powers of the parameters times a function that varies little. A *tube* is a box in the parameters together with polynomials for these functions and radii around them. Lean's kernel checks (`NKDSharp.V2.checkNK2`, a Newton-Kantorovich test with integers) that over the whole box exactly one zero lies within the radii.

A *window* is a region in the parameters. A tree of cuts divides it into the boxes of the tubes, and neighbouring tubes hold the same zero. So the files of one tree show: over every point of the window exactly one zero lies in the tubes, and at this zero a condition holds in all three rotations (`TriHoldQ`), by which it is not needed. Zeros outside of the tubes are not spoken of here.

| files | number | content |
|---|---|---|
| `FARB1.C.*` | 96,065 | up to eight tubes, each a certificate (whole numbers) and its check |
| `FARB1.K.*` | 96,022 | for the same tubes: the condition holds at every zero in the tube |
| `FARB1.T.<window>.*` | 52,304 | 658 trees: `Defs` (window and chart), `P<i>` and `J<i>` (parts of the tree with their cuts), `Top` (exactly one zero in the tubes over every point of the window, `piece`), `K<i>` and `KTop` (the condition at every zero in the tubes, `hold`) |
| `FARB1.FAR.*`, `J.*`, `JD.*`, `JG.*`, `N.*` | 254 | sides on which two trees, or a tree and another chart, meet |
| `FARB1.<name>V<n>` | 33 | the definitions and general theorems behind them, written by hand |

## How to call it

```
bash make.sh FARB1.T.ANA18.Top OUT      # one file
bash make.sh short OUT                  # all 148,613 files but the certificates, 0.5 GB
bash make.sh certificates OUT           # the 96,065 certificates, 28 GB
```

It needs Python 3.8 or later without further packages, the program `zstd`, and for the certificates a C++ compiler. A single file takes about a second. Nothing is read outside this folder.

## What is computed and what is data

**The certificates.** Two long lists make up nearly all of a certificate: the polynomials of degree 6 for the ten functions, and an approximate inverse matrix. `program/tubecert.cpp` computes them again from the short numbers of the certificate (box, exponents, centre): it follows the zero to 343 points of the box by Newton's method, fits the polynomials, and inverts the matrix at 27 points. It uses plain double precision numbers with `+ - * /` and the square root, in a fixed order, and no library function, so every machine gets the same digits; it has to be built with `-ffp-contract=off`, as `program/make.py` does. The first program used a numerical library, whose last digits depend on the machine and are now part of the texts. These last digits cannot be computed again. They are kept as distances from the computed numbers, in `data/certificates/` (2.2 GB, about 23 kB a file). The record of a file is one line of hexadecimal digits, packed as a zstd frame of its own; `index.tsv.zst` says in which of the two tables it lies, where it begins and how long it is. So the text comes out byte for byte.

**The short files** are written from templates and tables in `data/short/` (25 MB) by `program/fill.py`, which explains their form at its beginning. The trees were found by a search that cuts a box as long as its tube fails the test. The search is not part of this folder; Lean checks every tube and every cut again, and a wrong one would be refused.

## Same bytes

All 244,678 files were written with these programs from these data and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. For the certificates this was done file by file when their records were made, and once more for 5,000 of them, drawn at random, with the finished folder.

A changed record is noticed: in a trial with 48 records, 24 with one changed digit and 24 with one changed bit in the packed table, the program stopped every time and wrote no text. Four different builds of `tubecert.cpp` (without optimisation, and with the strongest one for the newest processors) gave the same bytes.

The heads of the files name the programs that wrote them first, with the short name of their maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false`
