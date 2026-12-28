# Boxes beside the pole: certificates and pieces

This folder belongs to the 127,117 Lean files of the package `KTP1` (inputs 24 to 27, the far part beside the pole). 76,035 of them are certificate files, some 114 GB of text together. The program here makes them again, byte for byte, out of 31 MB of tables. The other 51,082 files are short; they go out as texts (`texts.list` names them).

**What they are for.** The far part beside the pole is covered by 408 pieces, `KTP1.<piece>`. A piece is a box of three parameters (w, q, t). Over a piece the limiting equations have 120 classes of solutions, one for each start solution. A solution is described by seven complex unknowns in one of 13 charts. For every class the box is cut into smaller boxes, and over each of these stands one certificate.

| file | number | what it holds |
|---|---|---|
| `L<class>_<n>` | 76,035 | at most eight certificates of one class. `ok`: the test `certOKF` answers yes, so over the whole box a solution of the equations lies within the stated radii of the centre polynomials (the file `K` draws this from it). `cv`: the light record above it, polynomials of degree 3, contains this enclosure. `ts`, `td`: the closing test, the phase test and the rectangle test answer yes on the record, taken whole or cut into parts |
| `K<class>` | 48,960 | the boxes of the class cover the piece, each with its record and the facts read off from the tests (`cov`) |
| `CD`, `LU`, `PH`, `UD`, `SB` | 1,714 | numbers of the piece: one rectangle for each class, the phase tests, the tube of the outer pair, the boxes of the pair test |
| `Piece` | 408 | the pair tests between the classes, and the piece itself, put together from the 120 classes |

## How to call it

```
bash make.sh KTP1.PZ12.L5_0 OUT          # one file, to OUT/KTP1/PZ12/L5_0.lean
bash make.sh --all OUT 64                # all 76,035 files with 64 processes
bash make.sh --compare SUMS 64           # writes nothing; SUMS: lines  module TAB SHA-256
bash make.sh --list                      # the names
```

It needs Python 3.8 or later without any package, and a C compiler. A certificate takes about .25 seconds, a file about 1.3 seconds on the average, all files some 28 processor hours. One file by itself takes some seven seconds, because the tables are unpacked at every call. The table holds the first 16 digits of the SHA-256 of every published text; if a text comes out otherwise, the program names it and ends with code 3.

## How a certificate is made

A certificate is a function of its box and of the way on which the solution was followed to it. So `data/files.tsv.xz` holds for each certificate only the box, this way (which start values, which cell, which boxes in between), the degrees of the polynomials, and number, name and cuts of the closing test. Nothing is searched any more.

The boxes in between are those through which the first search came. A box over which no certificate was found was halved, along the axis whose worse half came nearest to a certificate; where the certificate was good and only the closing test failed, along the axis with the largest terms of degree 4 and more. The first class of a chart began with the whole cell, the other classes with the boxes of the first one.

For six certificates in five files this way is not known any more. Their numbers stand in `data/given.json.xz`, and the program takes them from there.

1. `program/zeros.py` follows the solution from the start values (`data/starts.json`, three sets of 120 solutions) by Newton's method through the equations of the chart (`data/charts.json`), first to the middle of a cell, then from box to box.
2. `program/certificate.py` computes the solution at 1,331, 2,197 or 3,375 Chebyshev nodes of the box, fits polynomials of degree 8, 10 or 12 to it and of degree 5, 6 or 7 to the inverse of the Jacobian, rounds them to units of 2^-64 and looks for the radii. The test itself uses whole numbers only (`program/rowtest.c`).
3. `program/records.py` turns the certificate into the record of degree 3 and moves it to the parts of the box, in whole numbers.
4. `program/leanfile.py` writes the text.

## Why the digits are the same on every machine

The certificates were first made with numpy on several kinds of processors, and the last binary digits of such a fit depend on the kind: on the order in which a sum is added and on which products are rounded alone. `program/numbers.c` does each of these steps in the order of each kind, and the constant matrices of the fit stand in `data/fit.xz` for each kind (`program/make_fit.py` shows how they were made). The table names the kind of every certificate with a letter. So neither numpy nor a certain processor is needed. The programs must be compiled without contraction of a * b + c (`-ffp-contract=off`, as `program/numbers_c.py` does it).

Tested with Python 3.13.5 of Debian 13 (glibc 2.41) and with Python 3.14.4 (glibc 2.43), on x86-64 processors.

## Same bytes

All 76,035 certificate files were written by the program of this folder, under Python 3.13.5 of Debian 13 without any package, and the SHA-256 of every text was held against the published one: 76,035 the same, none different. The 51,082 short texts were held against the same list: 51,082 the same.

For 215 of the 408 pieces the first texts were lost, and they were printed again out of the compiled files. Such a text lacks one remark, the margin of a closing test, which no compiled file keeps. The table says where, and the program leaves it out there.

## Compiling

Lean 4.35.0. The files were compiled with `--threads=1 -DElab.async=false -Dweak.linter.all=false`. Lean reads only the files that a text imports; it reads no data file and starts no other program.
