# Two solutions that meet inside a box, in tubes over squares

This folder writes the 5,054 Lean files of the package `NPPRS`. They are read by the 48 files `NPRLF2MQ.WBFm.<box>.Piece` and `NPRLF2MQ.WBFp.<box>.Piece`, below the theorem `G1NPA.TOP.UAV1` (inputs 24 to 27).

## What the files say

Over a box of three parameters a system of seven equations has two solutions that come so close that they may meet. They are written as c + h v and c - h v with h^2 = D. The seven numbers c, four numbers of v (the others are fixed) and D are ordinary functions of the parameters and solve a system of twelve equations, also at the points where D = 0 and the two solutions are one. There are 323 such pairs, 2 to 12 for a box.

| files | number | content |
|---|---|---|
| `NPPRS.<pair>Q` | 323 | the certificate of the twelve functions: polynomials with whole coefficients, their radii, an approximate inverse of the derivative, and the test in Lean's kernel (`ok`) |
| `NPPRS.<pair>R` | 323 | the values that h can take are covered by squares in the complex plane, by a tree of quarters (`rg`) |
| `NPPRS.<pair>T<n>` | 2,147 | up to 48 squares each, 95,527 in all. For each square one tube that holds c + h v for every h of the square with h^2 = D (`tk`), a record of cubic polynomials that contains this tube (`cv`), and the test that an expression has a positive real part on it (`ts`), where needed on parts of the box, each with a record of its own (426,674 parts) |
| `NPPRS.<pair>X` | 323 | all together: at every point of the box there is such a pair, and each c + h v with h^2 = D lies in one of the tubes (`hpair`) |
| `NPPRS.<pair><box>PH` | 323 | a second expression has a positive real part on every tube, and the pair counts as one entry of weight two on the box (`ent`) |
| `NPPRS.<pair>Ch`, `ChH`, `ChJ`, `ChJ_ok`, `E` | 1,615 | the twelve equations as a straight-line program and their agreement with the seven equations; the same for every pair but for the names |

## How to call it

```
bash make.sh NPPRS.MpFmFW17841788Q84088508G1475615040all1820s0T2 OUT      # one file
python3 program/write_all.py data OUT 16 'NPPRS\..*s0T[0-9]+'             # all files whose name fits, 16 processes
python3 program/write_all.py data - 16                                    # writes no text, only compares all 5,054 SHA-256 sums
```

It needs Python 3 and nothing else. One file takes a few seconds, all 5,054 (10.4 GB of text) about a minute with 48 processes. `make.sh` reads nothing outside this folder.

## What is computed and what is stored

A search in floating point found each pair, its squares and its cuts once. Stored are its results: the numbers of the 323 certificates (`data/numbers.tsv.xz`, 15 MB), and for each pair the tree of squares and the cuts of the box of every tube (`data/boxes.tsv`, 1 MB). The texts that do not depend on the numbers are in `data/shapes`.

Everything in the 9.9 GB of the files `T<n>` follows from these: `program/exact.py` computes the tubes, the records, their parts and their rectangles in whole numbers. No floating-point number and no rounding of the machine enters, so every machine writes the same bytes. The numbers do not have to be believed: Lean's kernel computes every test on them, and a wrong number would make it refuse the file.

The search is not part of this folder.

## Same bytes

All 5,054 files were written with this program from the tables in `data/` and compared with the published list of SHA-256 sums of the Lean texts: every file is the same. `program/write_text.py` compares every text with its SHA-256 and stops with a message when another text comes out.

The heads of the files name the programs that wrote them first and their makers by short names. These names have no other meaning.
