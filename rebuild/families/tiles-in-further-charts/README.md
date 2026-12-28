# Tiles in further charts

A program with its tables: it writes 164,848 Lean files, each byte for byte as it was compiled. They come from some thirty packages; all have the same form. It is the program of the folders `tiles-in-seventeen-corner-charts` and `tiles-at-the-ends-and-beside-the-walls`, with the equations of 23 charts.

    bash make.sh S0L1WE.P1.A804c5 OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

| names | files | leaves | chart (first word of the test) |
|---|---|---|---|
| `S0L1H5.LU.<..>`, `S0L1H5.LP.<..>` | 61,718 | 61,718 | `S0L1T4R` |
| `S0L1WE.P1.<..>` | 47,486 | 47,486 | `S0L1WAN` |
| `S0LhN1.P1.<..>` | 13,405 | 13,405 | `S0L1WN` (7,067) and `S0LhN` (6,338) |
| `S0L1WS.P1.<..>` | 2,605 | 2,605 | `S0L1WS` |
| `FarPoleW1C1.K.<..>` | 23,744 | 23,744 | `T0eEqMA2` (20,043), `T0eEqMA2S2` (266), `T0eEqMCS1` (3,409), `T0eEqMCS2` (26) |
| `P1B4H1.S0L.<..>`, `B4ER1.S0L.<..>`, `B4ET.S0L.<..>`, `FarS0W1H<n>.S0<..>` | 10,703 | 44,654 | `P1B4Cu` |
| `C146T1EF<..>`, `C146T1H4PCQ<..>` | 3,132 | 23,617 | `T0eC` |
| `TH4.EcP<..>`, `TH4.Strip.<..>`, `TH4.RegL<n>` | 730 | 3,885 | `T0eC` (3,739), `T0` (146) |
| `JS4ZC.<..>` | 629 | 7,515 | `T0eENC` |
| `EqWallLay.K.<..>`, `EqWallLegD<..>` | 515 | 1,377 | `T0eEqMA2` (90), `T0eEqMDMS0` to `2`, `T0eEqMDPS0` to `2` |
| `EndMW<..>` | 54 | 430 | `MW` |
| `FamsPhgR1.T0<..>`, `C143CORNR.T0L.<..>`, `P3sSlab1.AUQ.<..>`, `GBQ1<..>`, `GB4<..>` | 127 | 758 | `T0` (507), `T0sAUQ` (235), `T0h` (12), `T0FS` (3), `T0eC` (1) |

The names of all files stand in `names/`. (The other files of these packages, which join the tiles or speak about their covers, are not here; a few more tiles stand in the common library or go out as texts.)

## What a file says

The solutions of a system of equations for central configurations of four bodies depend on the masses. A chart describes a part of them by nine to twelve complex unknowns z, as many equations, and three parameters: two real ones t1, t2 and a third, p, that may be complex. A *leaf* is a small box: two intervals for t1 and t2 and a disc for p. Most files hold one leaf, the others up to 25.

For each leaf a file has

* one long number (`zN`, `z_..`), in which the zero of the equations over the box is packed as polynomials of degree 6 in the three parameters (coefficients in units of 2^-32),
* another one (`yN`, `y_..`), with an approximate inverse of the matrix of derivatives as polynomials of degree 1 (units of 2^-14),
* a theorem (`leaf_ok`, `leaf<k>_ok`, `ok..`): the kernel computes the test `checkLeaf` on these numbers and two lists of radii, and it answers yes: over the whole box there is exactly one zero within the first radii of the polynomials, and it lies within the second radii. In some charts the test also says that on the circle of 15/16 of the radius one unknown differs from its value in the middle of the disc by more than a given amount.

What the unknowns and the parameters of a chart mean is said in the head of its module in the common library, `EndCanonT<chart>V1` (for `S0LhN`: `EndCanonF60TS0LhNV1`).

## What the program does

* `program/tiles.c` computes the two long numbers of a leaf from its box and a zero near the middle: Newton's method at 49 x 81 points of the box, then the polynomials that fit best (at these points they are plain sums), then rounding to whole numbers. In double precision; nothing in it has to be trusted, Lean checks every leaf in whole numbers. The program does not compute the test: the radii stand in the texts.
* `program/write_text.py` finds the entry of a file and puts the numbers into its text.
* `data/entries/`: for each file its text with a mark in place of every long number, and for each leaf a zero near the middle of the box (five digits). The boxes and radii stand in the texts. `data/charts.json`: the equations of the charts and their derivatives as straight-line programs, the same as in the modules `EndCanonT<chart>V1`.

The boxes and radii were found by programs that are not in this folder.

There are 231,194 leaves. In 10,805 of them some coefficients in our file are not those that the program finds; the table has these places and their differences. Nearly all of them (10,023 leaves) are single coefficients that differ by one unit, most often the first number of the inverse in the chart `P1B4Cu`; more places differ in some leaves of the charts `T0` and `T0eC` with a large disc.

It needs Python (tried with 3.13 and 3.14), a C compiler (`cc`, or `CC=..`; tried with gcc 15.2) at the first call and the command `zstd`; no packages. All operations are written out and compiled without contraction, so every processor gives the same bytes.

## Checked

All 164,848 texts were written by this folder as it stands (`--all`, Python 3.13.5 on Debian 13, AMD processor, the C program compiled with gcc 15.2) and compared with the list of the files that were compiled: 164,848 equal, none different. A draw of 289 files, some of every family, was written on an Intel processor as well: 289 equal.

## Time

A file takes one to three seconds on one processor, most of it to open the table; a leaf .03 to .2 seconds. All files together less than eight processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
