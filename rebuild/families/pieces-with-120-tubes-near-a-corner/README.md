# 120 tubes over a box near the corner

This folder writes 47,554 Lean files, all modules `MMCT1P.C<box>R<root>..`: 1,829 pieces of 26 files over 957 boxes.

## What the files say

A box is given in three parameters (one of five charts: W, PW, QW, UW, R) near the corner where two of the three masses are small. Over a box, for one of two
roots, a piece holds 120 records. A record is a tube around one solution of a small system of polynomial equations (5 to 9 unknowns): its centre is a Taylor
polynomial of degree 8 in the three parameters, with an inverse matrix of degree 4, radii, a few atoms and up to fifteen keys, all as whole numbers.

* `..RecV1`: the box, the 120 records, the record of the tube U that all of them share in the first unknown, and for each pair of tubes the number of the
  key that keeps them apart. Only these files hold numbers (about 30 MB each).
* `..Ch0V1` to `..Ch11V1`: the kernel evaluates the test `chunkBC` for ten records each: over the whole box the tube holds exactly one solution of its
  system, and one of the atoms, an inequality, shows that this solution belongs to no solution of the full problem.
* `..Sep0V1` to `..Sep11V1`: no two of the 120 tubes meet.
* `..V1`: puts it together; `piece` (`RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`) says: no point of the chart `LeadCoreS 1` with its parameters in the box has
  its pair (u2, u3) in the tube U of this piece, because the 120 tubes hold all solutions that there are, and none of them fits.

`E6` in the name of a piece: the atoms of the classes near the corner are taken from a shorter list, because the general theorem covers no others.

## How to call it

```
bash make.sh MMCT1P.CPW_48_0_896R2E6Ch3V1 OUT       # a file without numbers: at once
bash make.sh MMCT1P.CPW_48_0_896R2E6RecV1 OUT       # the records: 3 to 10 minutes with 8 processes
```

It needs `zstd`, a C compiler and Python 3 with numpy, mpmath and python-flint (without python-flint the same integers take some twenty times longer);
`PYTHON=..` names the interpreter, `LANES=..` the number of processes (8 if nothing is said). It reads nothing outside this folder (`INPUTS.tsv`: none).

Memory goes with the number of processes, 0.7 to 1.5 GB for each: with 8 of them a record takes 6 to 12 GB, with `LANES=2` it takes 2 to 3.5 GB and about three
times as long. If memory is short and the system ends one of the processes, the call gives no error but waits for ever; then stop it and set `LANES` lower.

## What is computed and what is data

`data/boxes.tsv` has a line for each box: chart, middle and half widths, the parameters mu, th, t of the middle, its pieces. `data/kinds/<chart>.json.zst` holds
the equations as short straight-line programs, made once by a computer algebra system. Everything else is computed:

* `program/starts.py`: a start point for each class, by Newton steps from a limit where the solution is known in closed form;
* `program/centres.py`: the solution on the torus around the box, its Taylor coefficients by the fast Fourier transform, the inverse matrix, the radii;
* `program/models.py`, `checks.py`, `atoms.py`: the test of the Lean functions in whole numbers, which decides the radii and picks the atom;
* `program/tubes.py`: the order of the records and the keys that keep the pairs apart.

## Same bytes

Every file that the program writes was written again with this folder and compared by SHA-256 with the file of the proof: the 45,725 files without numbers and
1,827 of the 1,829 record files. All are the same. This ran on AMD and on Intel processors with AVX-512; 23 of the record files, drawn at random, were also written
in a first test on both kinds of processors, with and without AVX-512.

Two record files are given as texts, in `data/two_record_files.tar.zst`, and `make.sh` takes them from there: those of the pieces `CW_r2_51o64_3o8_1o128R1` and
`CW_r3_23o32_1o4_3o64R1`. The program writes them with other last digits in one of the 120 records, because one start point differs in its last digit: the angle
of a complex number came from a vector routine of numpy. The start points that hang on such an angle were compared for all 1,829 pieces with those of the first
program. They are the same but in three pieces: these two and `CW_152_0_16R1`, which was written again and comes out the same.

The heads of the files name the programs that wrote them first; they are stored in the compiled files and therefore stay.

## The processor

The last digits of the centres hang on some 280,000 small systems of equations for each tube, and a linear algebra library solves them in an order that depends
on the processor. The files were made on processors with AVX-512. `program/small_systems.c` repeats that order step by step, so that every processor with AVX2
and fused multiplication (most since about 2013) gives the same bytes; `program/linear.py` compiles it into a folder of its own that is removed at the end.
Without a C compiler the same steps are done in Python, and a record file takes some ten times longer. numpy is used for sums and products of arrays and for the
Fourier transform only; on a processor without these instructions its products of complex numbers are rounded twice, and then a record file can come out with
other last digits. `make.sh` does not say so: compare with the published SHA-256. The order is that of OpenBLAS 0.3.34, found by comparing numbers.

## Versions

Lean 4.35.0. Made with Python 3.14.4, numpy 2.5.3, mpmath and python-flint.
