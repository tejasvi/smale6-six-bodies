# Tube records of the neck boxes

48,026 Lean files of about 2.3 MB each, some 110 GB of text, out of a program of 45 KB. Nothing but the name of a file is needed: it tells the box, and everything else is computed. Nothing is read from outside of this folder.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have up to 120 solutions (x, y, h12, h13, h23). A record belongs to one box and one root. It holds a tube around the root over the whole box and a tube around each solution: centres (polynomials of degree 6 in the three parameters), radii, an approximate inverse of the matrix of derivatives, and for each two tubes a number that says why they are disjoint. A solution whose tube does not pass the test is left out.

The kernel computes the test `recOK` of the module `D3PTMN3BRec_v1` on these numbers, and it answers yes (theorem `rec_ok`): the root tube, the tubes of the solutions, pairwise distinct solutions, one witness for each pair.

## Use

    bash make.sh N3BRecs.N3B_s17o128_r0_002.s17o128_r0_b43158 OUT

writes OUT/N3BRecs/N3B_s17o128_r0_002/s17o128_r0_b43158.lean. The program does not check whether a name is one of the 48,026: any box on the grid gets a file. About 40 seconds a file with one thread, measured on fully loaded processors (less on a free one), 150 MB of memory. It needs a C compiler, a processor with AVX2, and Python 3 with numpy and python-flint. CC=... and PYTHON=... name others than gcc and python3; we used gcc 15.2.0.

    python3 -B program/records.py LIBRARIES OUT MODULE MODULE ...

writes several files; LIBRARIES is a folder with newton.so and exact.so. make.sh shows how they are compiled and which three settings the environment needs.

## What is in the folder

- program/start_values.py: all solutions in the middle of the box, with 200 digits (FLINT), from one polynomial in seven variables (data/polynomial.txt.xz, 81,203 terms) and a norm of degree 120
- program/newton.c: Newton steps for 64 points side by side, plain double operations in a fixed order
- program/exact.py and exact.c: the test for a tube in whole numbers, the same integers as in the Lean check
- program/records.py: the equations, centres and inverses (discrete Fourier transform over 16 x 16 x 16 points), the witnesses, the text
- data/early_boxes.tsv: the boxes of the 1,322 files whose names begin with N3_, and for each of their 123 lists the box where the start values were found
- samples/: two texts as make.sh writes them

## The name

`N3B_s17o128_r0_002.s17o128_r0_b43158` is slab 17/128, root 0, list 002, box 43158. The slab k/128 means s from (k - 1)/128 to (k + 1)/128. The roots are numbered by |u2|. With 43158 - 40000 = 64 i + j the box is A from i/8 - 8 to (i + 1)/8 - 8 and Tau from j/4 to (j + 1)/4. The number of the list says nothing about the numbers. The files with N3_ belong to other slabs (k/128 or k/512) and have boxes of other sizes, listed in data/early_boxes.tsv.

## Versions and what repeats

This program has written all 48,026 texts, and every one has the SHA-256 of the published list (Python 3.14.4, numpy 2.5.3, on AMD processors). Samples came out byte for byte with Python 3.13.5 and numpy 2.5.5 too (python-flint 0.9.0 in both cases), on AMD processors (Zen 4) and Intel processors (Sapphire Rapids). The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that. Without these settings (tried on one text) the centres, radii and witnesses stay the same, only the inverses change in their last digits.

The first records were printed with `def`, the later ones with `noncomputable def`; the program knows which (function `word`).

## What Lean reads while it compiles such a file

Only the imported modules D3PTMN3BRec_v1 and N3BComposeV1. No data file.
