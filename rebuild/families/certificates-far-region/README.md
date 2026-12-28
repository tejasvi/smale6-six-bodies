# Certificates of the far region

This folder writes 202,120 Lean files byte for byte: all modules whose names begin with `FARC.` (67,168) and with `FARZC.` (134,952). They belong to input 3.

## What a file says

In the far region the equations of the problem become a system of six equations in six complex unknowns, with polynomial coefficients in three real parameters. The parameter region is cut into boxes. Over a box each solution is followed by itself: a file holds one to four **certificates**. For each of them the file proves one statement, `c0_ok`: a test on the numbers of the certificate gives `true`. What this means is proved once for all in the module `MixTMCheckV1` (`checkE_sound`): for every point of the box the system has exactly one solution in a small neighbourhood of the given polynomial.

A certificate consists of integers only (64 binary places):

| name in the file | what it is |
|---|---|
| `c0_pc`, `c0_h` | centre and half widths of the box |
| `c0_Xn` | the approximate solution: a polynomial of degree 8 in the parameters for the real and the imaginary part of every unknown, all coefficients packed into one natural number |
| `c0_Yn` | an approximate inverse of the derivative, polynomials of degree 4, packed in the same way |
| `c0_rR`, `c0_rI` | the radii of the neighbourhood |
| `c0_A2`, `c0_HC` | rectangles (centre and half widths) that contain the first unknown and the coordinates which later files compare |
| `c0_ok` | the test, a Krawczyk test over the whole box in integer arithmetic, evaluated by Lean's kernel (`by decide +kernel`) |

There are five forms of the test. All contain the same Krawczyk step; they differ in the number of unknowns and in which outputs have to be different from 0: `checkC0` for one solution, with the first two outputs different from 0; `FAR.checkCI` without this condition on the first output, `FAR.checkCS` without it on the second one, for places where that output passes through 0; `checkPF` for two solutions together that come close to each other (eleven unknowns), and `FARX.checkCF` for three or five solutions together (16 or 26 unknowns). The systems themselves stand in the modules `FAR.P.*`, `FAR.P2.*` and `FARX.P.*`; the files in `program/systems/` are the same straight-line programs as plain text.

## How to call it

```
bash make.sh FARZC.B1Z01_c1L_pM0 OUT
bash make.sh @names.txt OUT
```

It needs Python 3.8 or later without further packages, `zstd`, and a C++17 compiler with 128-bit integers (`g++`, or another one named in `CXX`). At the first call the search program is compiled into `OUT/.build`. Nothing is read outside this folder. A file takes about a tenth of a second (one solution), half a second (two), some seconds (five).

## How it works

A certificate is a function of its box and of the solution that is followed. So `data/` holds for every certificate only the box, the kind of equations, and a start value of seven digits for the solution. `program/certificate.cpp` finds the solution from there, computes the polynomials, the inverse and the radii in exactly the integer arithmetic of the Lean check, and makes the test itself before it prints anything. `program/write.py` packs the numbers and writes the text.

In one certificate out of seven (92,317 of 642,703) some coefficients of the solution differ in their last places from the ones in the proof, because the proof's search had come to the solution from another starting point. In 82,858 of them no coefficient differs by more than one unit of 2^-44; the largest difference in the whole table is 71,291 units, that is 4 * 10^-9. These differences stand in the table as corrections (field 7). The test is made after they are applied.

The floating point steps are written so that the result does not depend on the compiler or its options (`-ffp-contract=off`, no library type for complex numbers, `fma` only where it is written out).

## The table

`data/rows_<nn>.tsv.zst`, one line for each module, 64 parts by the first byte of the SHA-256 of the module's name modulo 64. Fields, separated by TAB: module; number of the head in `program/heads.json`; number of the first certificate and number of all certificates of the run (both stand in the head); then one field for each certificate, itself divided by `|`: number in the file; name of the test; kind of equations, class and chart, leaf; degrees; box (six integers, 80 binary places); start value (real and imaginary part of every unknown); corrections `i:k:d` (coefficient `k` of polynomial `i` is changed by `d` in its last place).

## Comparison with the published list

All 202,120 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same.

## Where the data come from

The boxes were found by a search that halves a box until the test holds. That search is not part of this folder and is not needed: every certificate is tested again here and once more by Lean.
