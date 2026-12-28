# Certificates of one solution in scaled charts

This folder writes 12,662 Lean files, all modules `B0SC..`. They are used in inputs 2 and 3.

## What a file says

Over thin slabs of the parameters some solutions of the six equations of the plain chart become very large or very small. There a certificate is made in another chart, in which the unknowns are scaled, and whole-number checks lead from it to the plain chart. A certificate is a small box in the two parameters s and d (rho2 = s - d, rho3 = s + d) with an approximate solution, its slopes, radii, an approximate inverse of the matrix of derivatives and the derivatives of this inverse, 269 whole numbers at 2^-80, and 29 to 57 further ones that describe the way to the plain chart.

| names | files | content |
|---|---|---|
| `B0SC.G<slab>.R<root>C<part>` | 3,480 | 810,390 certificates for solutions over slabs 52 to 71, in the charts `gchartf3` and `gchartf4` |
| `B0SC.P<slab>.R<root>` | 1,274 | 30,906 certificates in the charts `scaledf`, `scaled35f` and `cornerf2` |
| `B0SC.W<slab>.R<root>` | 1,272 | 8,992 certificates in the charts `scaledf` and `scaled35f` |
| `B0SC.K..` | 6,026 | for each of these files the two exclusions by themselves |
| `B0SC.VTJ3..`, `B0SC.VTG3..` | 275 | narrower boxes for some certificates: polynomials of degree three with radii |
| the others | 335 | the charts, the lemmas behind the tests, and files that put cells together |

A file `G`, `P` or `W` has one test for each certificate, `true` by the kernel, and the theorem `sound`: `RGC1H4.EngR.XOKE` of each certificate in the plain chart. `XOKE` says: at every point of the box in the parameters the box of the certificate holds a solution of the six equations, and neither this point nor the one with the three distances negated belongs to a configuration that is sought.

## How to call it

```
bash make.sh B0SC.G60.R22C4 OUT      # one text, some seconds
bash make.sh all OUT                 # every text; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.8 or later without further packages, `zstd`, bash and a C compiler (`cc`, or `CC=..`). No other folder is read. All texts together take some 5 hours of one processor.

## What the program does

`data/frames` holds the texts with marks in place of what is computed (`program/slabs.py` says which), 86 MB packed. For a file of certificates it keeps the boxes, one rough start for the solution over the first box and the 12 radii of every certificate; the radii take nearly all of the room. From these

1. `program/records.py` finds the solution over the middle of each box by Newton's method on whole numbers with 260 binary places and rounds it. The next box starts from the solution before, carried along its slopes. Slopes, inverse and the derivatives of the inverse are a short computation in double precision. `equations_a.py` to `equations_e.py` are the equations of the five charts.
2. The numbers that lead to the plain chart (`link`, `link_ratio`, `link_corner`) follow in whole numbers.

850,288 certificates come out of it, 7.3 GB of text. The files `B0SC.VT..` and the last group of the table stand in the frames as they are.

`make.sh` never writes a text with another checksum: the first 16 digits of every SHA-256 stand in the frames.

## What the digits depend on

The part in double precision was first done with numpy and its library OpenBLAS, whose order of steps hangs on the processor. `program/inverse.c` and `program/small_products.c` carry out the same steps one by one, in the order for processors with AVX-512. So every x86-64 processor with fused operations (since about 2013) gives the same texts. Powers of real numbers come from the C library (`pow`), and glibc takes other steps there on a processor without fused operations. This was tried with glibc told to do so: 2,788 of the 3,480 files `B0SC.G..` and 140 of the 1,274 files `B0SC.P..` came out with other last digits. The program notices the other checksum and does not write such a file.

## How far this was tested

All 12,662 texts were written by `make.sh all` of this folder and the written files have the SHA-256 of the list. The C part was the one that the folder itself had built in a plain Debian 13 system without network (gcc 14.2); the run was on AMD processors (Debian 13, Python 3.13). In the plain system 24 calls at the same moment, into a folder with a blank in its name, gave the right texts as well. Another hand wrote all of them a second time, with the C part compiled by gcc 15.2: the same texts. The C part itself gives the same digits without the fused operations of the processor (tried on five files, one for each chart).

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The option field of the map has a question mark because the command line of the run is not certain; the texts set `autoImplicit false` themselves.
