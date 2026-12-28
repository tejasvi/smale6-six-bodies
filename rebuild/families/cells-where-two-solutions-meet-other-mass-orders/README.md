# Cells where two solutions meet, other orders of the masses

This folder writes 2,245 Lean files, all modules `F2FBH2..`. They are used in input 3. They are the sisters of the files `F2FB..` (folder `cells-where-two-solutions-meet`), for two other orders of the three masses in the charts (`mx2`, `mx3`).

## What a file says

In some cells of the parameters two solutions of the equations come close to each other and meet. There a test for a single solution fails. So the two are taken together: their coordinate E is a root of a quadratic polynomial X^2 - S X + P, the other coordinates are linear in E, and the eleven numbers B, S, P and the coefficients of the linear functions are the unknowns of one regular system. A certificate is a small box in the three parameters with an approximate solution of this system, its slopes, an approximate inverse of the matrix of derivatives and radii, 2052 whole numbers at 2^-80.

| names | files | content |
|---|---|---|
| `F2FBH2.CL.<cell>.<order>.<chart>_f<n>` | 192 | numbers only: the certificates of pair n over the cell; smaller boxes inside them, with the certificate restricted to each, the way in which the two solutions are separated there, and a box around each of the two |
| `F2FBH2.CLK..` | 1,076 | the test `kcheckT` of the certificates (a Newton test in whole numbers) gives `true`, by the kernel |
| `F2FBH2.CLS..` | 896 | the tests `subBoolCC` and `discsOK` of the smaller boxes give `true`, by the kernel |
| `F2FBH2.CT..`, `F2FBH2.CTF..` | 81 | for one cell and one chart, for each of twelve pairs: `F2FB.ClusterEx3W`, see below |

`F2FB.ClusterEx3W` says: at every point of the cell that lies in a window there are a root of the outer equation and a monic quadratic polynomial, and both roots of this polynomial solve the other equations of the chart; the block of each lies in a listed set, and a condition keeps it apart from the blocks of other solutions. When the two solutions meet, the polynomial has a double root.

## How to call it

```
bash make.sh F2FBH2.CL.c306_l.mx2.R2_72App_em_f0 OUT  # one text: some seconds, the largest data files some minutes
bash make.sh all OUT                                   # every text; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.8 or later without further packages, `zstd`, bash and a C compiler (`cc`, or `CC=..`). No other folder is read.

## What the program does

`data/frames` holds the texts with marks in place of what is computed (`program/two_meet.py` says which), 9 MB packed. For a certificate it keeps the box, a rough start for the solution (eight binary places) and the 22 radii. From these

1. `program/certificates.py` finds the solution by Newton's method on whole numbers with 260 binary places and rounds it; slopes, inverse and the derivatives of the inverse are a short computation in double precision. `equations_minus_2.py`, `equations_plus_2.py`, `equations_minus_3.py` and `equations_plus_3.py` are the equations of the four charts.
2. `program/leaves.py` restricts a certificate to a smaller box, separates the two solutions there and lays a box around each, all in whole numbers.

23,358 certificates and 327,064 smaller boxes come out of it, 2.7 GB of text. The files of tests are written by pattern.

`make.sh` never writes a text with another checksum: the first 16 digits of every SHA-256 stand in the frames.

## What the digits depend on

The part in double precision was first done with numpy and its library OpenBLAS, whose order of steps hangs on the processor. `program/inverse.c` and `program/small_products.c` carry out the same steps one by one, in the order for processors with AVX-512 and in the order for those without it; the frames name the order for every file. So every x86-64 processor with fused operations (since about 2013) gives the same texts. Powers of real numbers come from the C library (`pow`), and glibc takes other steps there on a processor without fused operations. This was tried with glibc told to do so: 176 of the 192 files `F2FBH2.CL..` came out with other last digits; no other file of this folder holds such numbers. The program notices the other checksum and does not write such a file.

## How far this was tested

All 2,245 texts were written by `make.sh all` of this folder and the written files have the SHA-256 of the list. The C part was the one that the folder itself had built in a plain Debian 13 system without network (gcc 14.2); the run was on AMD processors (Debian 13, Python 3.13). In the plain system 24 calls at the same moment, into a folder with a blank in its name, gave the right texts as well. Another hand wrote all of them a second time, with the C part compiled by gcc 15.2: the same texts. All certificates of this family follow the order of steps for processors without AVX-512.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The option field of the map has a question mark because the command line of the run is not certain; the texts set `autoImplicit false` themselves.
