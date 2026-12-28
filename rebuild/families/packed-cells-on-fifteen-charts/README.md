# Certified cells on fourteen charts

59,442 files of input 33 with one to sixty-four packed cells each (882,714 cells in all; the charts are fourteen, the name of the folder counts one too many). The program writes them byte for byte, but for one comment line in 52,835 of them
(see below, "One line that was changed"). A cell is a box in three parameters together with a tube around one
root of a system of eleven equations; the numbers of its certificate are packed into one long hexadecimal integer. The theorems of a file say that the test of the
packed cells (`EBF2C.EscG1ChunkV2.okRange` or `cellOK`), computed by Lean's kernel, answers yes; in some files the kernel computes a fast form of the test
(`f_k`) and `ch_k` follows from it. A theorem of the library concludes from the test that at every point of the box the tube holds exactly one root of the equations.

    bash make.sh MODULE OUT          one file, one to four seconds
    bash make.sh all OUT LANES       all files, some 30 GB; some ten processor hours; prints  module TAB SHA-256

| package | files | cells | charts |
|---|---|---|---|
| `ENDCOV1E` | 23,153 | 267,270 | q, y, p, m, mn |
| `S3sLowGD` | 12,765 | 181,586 | h, y |
| `ECW2E` | 6,515 | 28,002 | n, m, mn, p, q |
| `CTYPEB1E` | 5,143 | 47,592 | m, p, mn, q, n |
| `EBF2F` | 1,899 | 8,483 | 5e, 5r, e, 5sm, 5sp |
| `EXF` | 1,823 | 33,298 | m, n, p, mn, q |
| `C13FES` | 1,565 | 99,538 | s0, s1 |
| `EBF2C` | 1,494 | 23,800 | s0 |
| `ECW2S` | 1,339 | 85,474 | s0, s1 |
| `CK1S` | 1,137 | 17,984 | s0, s1 |
| `C31HX` | 727 | 16,892 | mn, q |
| `C13FDS` | 661 | 41,984 | s1, s0 |
| `C13FSS` | 411 | 25,927 | s0, s1 |
| `EBF2E` | 383 | 2,065 | q, y, h |
| `CFJUNCI1BE` | 361 | 2,136 | q, y |
| `ECW2X` | 66 | 683 | m, mn |

## One line that was changed

In the packages `S3sLowGD`, `ENDCOV1E`, `CTYPEB1E`, `ECW2E`, `ECW2X`, `EBF2E`, `EBF2F`, `EXF`, `C31HX` and `CFJUNCI1BE` the comment above the numbers named working notes of the
makers and the folder of their program; these words were taken out (a neutral head). Lean keeps this comment in the compiled file. Everything else in these 52,835 texts,
the number of lines too, is as in the published list: with the old words put back every one of them has the SHA-256 of that list. `data/new_sums.tsv.zst` has for each of
them the name, the SHA-256 of the published text and the SHA-256 of the text as it is written here. The files of the other six packages were not changed.

## What the program does

`data/<first parts of the name>.xz` holds one line a file: the last part of its name, a short code of its form, and for every cell

1. the box: centre and half widths (binary fractions, exact),
2. the root at the centre of the box, with six digits,
3. the rounding level (0 to 3), and ten times the number of the choice of steps (2, 8, 32 or 128 steps from the centre of the box to its edge),
4. the eleven outer radii of the tube for the real parts, the differences of those for the imaginary parts (0 = equal), the eleven inner radii, as multiples of 2^-64,
5. the numbers of the coefficients whose last digits in the finished file differ from those computed here, with the difference,
6. in some packages 64 random bits with which the packed integer begins; elsewhere they are made of the name of the file.

`program/fixed.c` (written out for the charts by `program/make_c.py`) follows the root by Newton steps from the centre of the box to a thousand points around it and takes the
Taylor coefficients of the root (degree at most 6) and of the inverse Jacobian (degree at most 2) as Fourier sums. `program/cells.py` rounds them, packs radii, box
and coefficients into one integer a cell and writes the Lean text. The equations of the charts stand in `program/rows_<chart>.py`.

The texts are the same byte for byte on every machine: only + - * / on 64-bit numbers are used, each operation rounded by itself, in a fixed order, and no routine of
a linear algebra library. `program/fixed.py` does the same in python with numpy; it is used where there is no C compiler. The radii come from the search that
found the certificates; it ran on several kinds of processors, therefore they stand in the table.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

For 729,038 of the cells all 4,268 coefficients come out as they stand in the file; 153,676 have such differences, most of them a few units in the last place.

Compared: every file was written once by this program from these tables alone. 6,607 of them have the SHA-256 of the published list of the texts, and so have the 52,835
others with the old words in the one comment line.

## Versions

Python 3.10 or newer (its standard library) and a C compiler, tried with gcc 15; or, without a compiler, numpy (tried with 2.5.3). It reads no file outside this
folder (`INPUTS.tsv`: none).

## Compiling the files

Lean 4.35.0 with `-DElab.async=false`; whether every file was compiled with one thread was not collected, so `MAP.tsv` has the option with a question mark. A file reads nothing
while it is compiled and starts no program. Its imports are the decoder of the packed cells `EBF2C.EscG1ChunkV2`, the chart, and for the fast form the module of that form.
