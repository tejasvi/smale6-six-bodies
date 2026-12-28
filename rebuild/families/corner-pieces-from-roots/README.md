# Pieces at one corner of the parameter region, written from the roots

This folder writes 165,876 Lean files: all modules whose names begin with `NPMPP1`, `NPMPP2`, `NPMPP1O`, `NPMPP2O`, `NPMPP1R`, `NPMPP2R` and `NPMPP2L`. They are used in inputs 24 to 27.

## What the files say

A cell is a box `w0 <= w <= w1`, `q0 <= q <= q1`, `t0 <= t <= t1` in three real parameters. Over such a box all solutions of a system of polynomial equations in seven complex unknowns are followed (120 of them in the far and the older cells, more in the near ones), and besides them a root `u` of one further equation. The last file of a cell, `Piece`, proves

> there is no point of the chart `CHTail.LC.LeadCoreS 1` whose parameters lie in the box and whose `u` lies in the tube of this cell

(the type is `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`).

| file | number | content |
|---|---|---|
| `L0`, `L1`, .. | 89,165 | up to 24 solutions each, in the light form: every solution one packed number of 91,456 bits, and one integer test in Lean's kernel: a tube around the solution over the whole box, a quantity that is positive on it, a rectangle that contains it |
| `LU` | 16,100 | the box as packed numbers and the expressions of the disc test |
| `UD` | 19,268 | the tube around the root `u`, and that it holds one root only |
| `Piece` | 19,268 | the solutions together, a test of every pair of them, and the theorem of the cell |
| `R0` .. `R3` | 10,364 | 30 solutions each in an older form (linear centre, packed decimal numbers) |
| `B0` .. `B3` | 2,308 | 30 solutions each in the oldest form (plain lists) |
| `NPMPP1O.*`, `NPMPP2O.*` | 7,231 | owners: a point of a leaf of the parameter region whose `u` passes a test lies in one of the named cells |
| `NPMPP1R.*`, `NPMPP2R.*` | 2,151 | a whole leaf of the region is closed by its four owners |
| others | 21 | general modules of the family: charts and their keys, closing theorems |

All numbers are integers over 2^80, and every test is computed in Lean's kernel (`by decide +kernel`). So nothing here has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh NPMPP2.FCM.W824_832Q8408_8600T1008_1024.L0 OUT     # one file
LANES=8 bash make.sh all OUT NPMPP2.FCM NPMPP1.PC1N1W13         # every file of two groups (the first two parts of the name)
LANES=64 bash make.sh all OUT                                   # all files, 58 GB
```

It needs Python 3 (3.11 or newer, no further package; `PYTHON=/path/to/python3` in the environment, if it is not the first one) and a C compiler (`cc`, or its name in the environment: `CC=gcc`). A file called alone takes about a second, compiling `program/series.c` and reading the tables included; all files together take about two processor hours.
On a machine without a compiler `SERIES_LIB` can name a library that was compiled elsewhere (`cc -std=c11 -O2 -ffp-contract=off -shared -fPIC -o series.so program/series.c -lm`, and the same with `-DK=4 -o series.so4`).

## How it works

The texts are 58 GB, the data here 395 MB. Two things make them small.

1. Every text is a template with its row of a table (`data/texts`, `program/fill.py`).
2. The long numbers are not stored. A solution over a box is given by the equations of its chart (`data/charts`), the box, and THE SOLUTION AT THE CENTRE OF THE BOX AS 14 DOUBLE NUMBERS. From these `program/series.c` computes, with the same steps in double precision as the program that made the files: the Taylor polynomial of order three in the parameters (Newton's method on truncated polynomials), the inverse of the Jacobian and its three derivatives (centred differences). These are rounded to integers. Stored besides the solution are 14 radii and, for the light and the oldest form, 14 small numbers: the difference between the sides of the stated rectangle and a plain formula for them (`data/records`; the format is explained at the beginning of `program/write.py`). `program/branch.py` calls `series.c`, `program/crec.py` holds the formats of the numbers, `program/marks.py` puts them into the three forms.

Where a part of the solution is smaller than about 4 in a billion, its last binary digits are not in the finished files, and a few numbers computed from it would come out different in their last digits. For these a short list of corrections is kept (place and difference): 12,163 files have one, with two numbers a solution on the average over all.

## Where the data come from

The boxes were found by a search that divides a box until all tests pass; the solutions were followed by Newton's method from a few start points to the centre of every box; the radii come from an iteration that enlarges them until the integer test holds. These programs are not part of this folder: here their results are read back out of the finished files and written again.

## Same bytes

All 165,876 files have been written from this folder alone and compared with the published list of SHA-256 sums of the Lean texts: every one the same, none missing. This was done twice: with the processor's own fused step `a b + c`, and with that step written out in software, as on an old processor.

neutral head: afterwards a few words that named letters of our own work were taken out of a comment at the top of 4,366 files (4,360 owners and six general modules), with the same number of lines; the program writes them without these words. The other 161,510 files have the published sums. `data/new_sums.tsv.xz` has both sums of each of the 4,366 files side by side: module, SHA-256 of the published text, SHA-256 of the text as this program writes it. Lean keeps such a comment (`/-! .. -/`) inside the compiled file, so the compiled files of these modules have other sums too; statements and proofs are the same.

The last digits of double precision depend on the order and kind of the steps. The files were made with numpy, whose matrix routines (OpenBLAS) take other steps on processors with AVX-512 than on those with AVX2 only, and they were made on both kinds. `program/series.c` writes out the steps of both kinds, one by one, so the same bytes come out on every processor. The tables say for every file which kind it was: 143,285 files belong to the first kind or have no solution in them, 22,591 to the second.

Versions that gave our bytes: Python 3.13.5 and 3.14.4, gcc 15.2.0, glibc 2.41 and 2.43.

The heads of the files name the first maker and program of each form. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -j 1 -DElab.async=false --root=OUT -o FILE.olean OUT/FILE.lean`, with the compiled files that it imports on `LEAN_PATH`: first `UD` and `LU`, then `L..` (or `R..`, `B..`), then `Piece`, then the owners and routes. The key modules `NPMPP2L.KeyFRM`, `NPRLMPL.KeyMPN3` and `NPMPP2L.KeyMPT2` hold the equations; `data/charts` has copies of them as text, because the program reads the equations there. While Lean compiles such a file it reads only the files that it imports and starts no other program.
