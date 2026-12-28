# Tubes over the band boxes near infinity, second part: more boxes, and pairs of neighbouring boxes

This folder writes 79,761 Lean files (2.9 GB of text), all that `C143TRIO` has (68,951 files) and the 10,810 files of `C143CHLH.B10P`. They belong to input 20. The folder itself has 63 MB. It goes on where the folder `tubes-over-the-band-boxes-near-infinity` (package `C143CF`) ends: the same equations, the same kinds of tubes.

## What the files say

Six polynomial equations in six complex unknowns; the first mass is 1, the second (`x`) and the third (`y`) are real, and a complex variable runs along the solutions. Where the solutions leave every bounded set while the third mass is small, everything is scaled by powers of `K = x^(1/8)`. A *box* is a slab of `K` and an interval of the third mass; over it the solutions are followed by *tubes*. A tube is one natural number (some 12,000 hexadecimal digits in the mean) that packs its place (slab, disc in the complex variable, radii, scales), six polynomials that follow one solution, 36 polynomials for an approximate inverse of the matrix of derivatives, and 42 bounds, all as whole numbers at 2^-60.

**`C143TRIO`: 407 boxes.**

| files | number | what they hold |
|---|---|---|
| `Band.<box>.L`, `MixF.<box>.L`, `BandMix.<box>.L`, `Kill.<box>.L`, `KillMix.<box>.L` | 1,183 | lists of tubes over the slab of the box |
| `Band.<box>.P<n>`, `MixF.<box>.P<n>`, `BandMix.<box>.P<n>` | 18,598 | the kernel's tests of these tubes: there is exactly one solution in the tube at every point (head, six `rowOK`, six `colOK`); in `Band` and `BandMix` also that the tubes of the list go on where this one ends (a tree of quarters of its disc: `covPSL`, `covP`) |
| `Band.<box>.F`, `BandMix.<box>.F` | 594 | all tubes of the box together (`BandBoxOK`, `MixBoxOK`) |
| `Kill.<box>.K..`, `KillMix.<box>.K..`, `.F` | 29,208 | `KillP` for every tube: for each solution in it at which a certain polynomial in the distances (`satV2 S_F6`) is not zero, the first two coordinates are real, or the square of a certain expression (`m5Expr`) is not real or has no positive real part, or a certain determinant (`detMsExpr`) is not zero. It is tested on the tube alone (`KC`, `K7`) or on further tubes `nsA` into which the solutions go on (`KA`, `KD`, `KN`). `F` proves the four facts (`Four`) for the box |
| `KillR.<box>...` | 2,371 | the same for a box whose list was made longer |
| `UEdge.<box>...` | 16,997 | chains of tubes, each of which follows one solution over an interval of the third mass (`A`, `C_real`, `C_cplx`), and the test that the solutions in the other tubes of the box, for the third mass in this interval, lie in these chains (`X`) |

**`C143CHLH.B10P`: 465 pairs of boxes of `C143CF`.** 428 pairs have an edge of their slabs in common (`kline`), 37 lie over the same slab (`area`). `F` proves for one direction (`pair`): every solution that lies in the tubes of the one box, over the masses that both boxes have in common and with the third mass in a given interval, lies in the tubes of the other box.

| files | number | what they hold |
|---|---|---|
| `D<n>` | 4,122 | the tubes of the one box, cut to the common edge, and for each a tree |
| `R<n>` | 849 | the kernel's test that each cut tube is the tube of `C143CF` on that edge (`restrOK`, `restrOKp`) |
| `X<n>`, `W<n>` | 4,909 | the kernel's tests on the trees: each part of the disc is empty, or the third mass lies outside of the interval there, or the solution goes on in a tube of the other box (`treeX8`, `exclP8`); `W` tests a few further tubes |
| `L`, `F` | 930 | the lists and the interval; the theorem |

`MAP.tsv` has a line for each kind.

## How to call it

```
bash make.sh C143TRIO.Band.K1200.P0 OUT      # one file, about a second; .3 to some 10 seconds for a list of tubes
bash make.sh all OUT                         # all files, shared by all processors
bash make_many.sh NAMES OUT                  # all files whose names stand in the file NAMES, in one go
python3 program/write.py needs C143CHLH.B10P.B10_H13_K2793__B10_H13_K2792_UP__kline__w0__j.D0      # the texts of the other folder that this file takes tubes from
```

It needs Python 3 (3.8 or later) without further packages, and for the 1,183 lists of tubes in `C143TRIO` a C++ compiler (`g++` or `clang++`, or `CXX=..`). The first call that needs it compiles `program/pieces.cpp` and keeps the result in the folder for temporary files (`TMPDIR`).

3,847 of the files `C143CHLH.B10P...D<n>` take tubes from 247 lists of `C143CF`. The texts of these lists have to stand below OUT before, at their usual places; the folder `tubes-over-the-band-boxes-near-infinity` writes them. `INPUTS.tsv` and `names/` say which file reads which. If one is missing, the program says so and ends with code 3. The other 75,914 files need nothing from outside.

## What the program does

`program/write.py` writes the texts. `data/lists/` holds them without their long numbers and says which number comes in which place: a tube of the table, a tube of another folder cut to an edge, or a number that is stored there (the trees, and 243 tubes of `C143CHLH` whose source is not among the lists of `C143CF`).

`program/pieces.cpp` computes the 77,693 different tubes of `C143TRIO`, 128 a block (`data/pieces/`; how a tube stands there is said in `program/table.h`). It is the program of the folder `tubes-near-infinity-from-start-points`, byte for byte, with three more systems of equations in `data/systems.txt`:

1. The start is twelve short numbers of the table. Newton's method gives the solution at the middle of the tube and at 16 x 16 points around it, and the inverse of the matrix of derivatives there; a Fourier transform turns both into polynomials.
2. The table gives the small differences between these numbers and the ones that were found first, in units of the last place. They come from the way on which the first program had reached the middle.
3. The 42 bounds are computed exactly in whole numbers (`program/exact.h`), and all of it is packed into one number.

One block of the table begins with 108 tubes of another package that no file here reads; one of them stands as a number in `data/pieces/stored.xz`.

A cut tube needs no solving (`cut` in `write.py`): on the edge `u = 1` or `u = -1` of the slab a polynomial in the slab variable `u` is the sum of its rows, or their sum with alternating signs; the new slab is a very narrow one round the edge (half width 2^-30), and everything else is copied. That gives 86,382 of the 86,625 different tubes of `C143CHLH` exactly.

The program compares every text with `data/sums.tsv.xz` before it lays it down; a text with another sum is not written, its name is printed, and the call ends with code 3. A sum shows only that the text is the one of the list. That the statements are true is for Lean to decide, which computes every test again.

## What the digits depend on

The tubes were first made in Python with numpy. `program/floats.h` and `program/linear6.h` take the same steps one by one, with +, -, *, /, square root and the fused product-sum only, so that every processor and every C library gives the same digits. The order of the steps is that of OpenBLAS (linear systems), NumPy (powers of complex numbers) and pocketfft (Fourier transform); their notices stand at the head of these two files. The three systems of `C143TRIO` are evaluated term by term as they stand in `data/systems.txt`.

## Same bytes

All 79,761 texts were written in one whole run by `make_many.sh`, the names in random order, from an empty start (below OUT lay only the lists of `C143CF`): 60 processes, 43 processor minutes, Python 3.13 on Debian 13. The sums were then taken from the written files: every one of them has the published SHA-256. No text was changed. Their heads name the programs that wrote them first.

Before that, when the table was made, each of its 77,693 tubes was opened once more by `pieces.cpp` and compared with the number in the text: 77,693 the same. `data/starts.txt` belongs to the program and holds start points for tubes of other packages; no tube of this folder uses it.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1; the options that a file needs stand in the file. No file reads or starts anything while it compiles; the imports are all it needs.
