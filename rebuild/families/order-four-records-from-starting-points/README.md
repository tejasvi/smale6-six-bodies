# Records of order four from starting points (input 25, label MM)

One program for 90,056 Lean files, 11,257 boxes of eight files each: `NPAMMF2.KTBN1W..` and `KTBN2W..` (the band, 7,588 boxes), `NPAMM1.PKN1W..`, `PKN2W..`, `PQN1W..`, `PQN2W..` (the near part, 3,669 boxes). `bash make.sh MODULE OUT` writes all eight files of the box to which MODULE belongs, byte for byte as they were compiled. As texts they would be some ten gigabytes.

## What the files say

A box is a range of three real parameters `w`, `q`, `t`; its six ends stand in the first comment of `Piece`. On it the equations have 120 classes of solutions in five kinds.

* `B0` .. `B5`: 20 records each. A record gives centres, slopes and terms of second order in the parameters, an approximate inverse and radii of seven complex unknowns, all as integers. The kernel evaluates its tests: for every parameter of the box the solution lies inside its discs, by a test of order four, the discs lie in the stated rectangles, and one quantity keeps a sign that excludes the solution.
* `UD`: the tube of the outer masses over the box, a record with one unknown.
* `Piece`: every class is excluded and any two classes are different (7,140 pairs); together: no point of the chart `LeadCoreS 1` with its parameters in the box has its pair (`u2`, `u3`) in the tube of the box, the one of `UD` (`RGK1.D3G.PieceC`). Points over the box with another pair belong to other pieces.

## Where the numbers come from

`data/starts` holds for each of the two slots `N1`, `N2` the 120 solutions at 16 parameter values, as found by the search. `data/cells.tsv.zst` holds for every box: name, slot, the six ends as fractions, edition, least radius of the tube, letter of the processor. `data/equations.json.zst` holds the equations and the tests as Lean prints them. The program follows the 120 solutions from there to the middle of the box by Newton's method, computes derivatives, inverse and radii, and tests everything in exact integers before it writes.

The editions are the switches with which the texts were made on different days: `2` (986 boxes) and `5` (6602) in the band, `a` (773), `b` (51) and `c` (2845) in the near part; `program/make_text.py` lists them. The least radius is 0.025, with these exceptions: 0.0275 for 87, 0.029 for 10, 0.030 for 22, 0.0341 for 2, 0.038 for 20 boxes.

## The last digits are the same on every processor

For small linear systems, inverses and products numpy (OpenBLAS) takes other routines on a processor with AVX-512 than on one without, and these round differently. The texts were made on two kinds of processor; the last field of `cells.tsv.zst` says which: A (6,260 boxes) = with AVX-512, H (4,997 boxes) = with AVX2 only. `program/kernels/small_steps.c` writes out the steps of these routines one by one, for both kinds; `make.sh` compiles it, and without a compiler `program/small_steps.py` takes the same steps in plain Python. So the letter decides and not the processor: any x86-64 processor with a fused multiply-add (since about 2013) gives every text with its published sum. Shown on 24 boxes drawn by lot over all editions, both letters and all radii: written on an AMD and on an Intel processor with AVX-512, and once more with AVX-512 switched off for numpy and its library, all 192 files have the SHA-256 of the list each time.

## Versions and time

Python 3.12 or later (tried: 3.14.4 and Debian 13's 3.13.5), numpy 2.5.3, mpmath, zstd, and a C compiler (cc, gcc or clang). The compiler does two things in `make.sh`: it builds `program/same_digits.c`, which is laid in front of the C library, because abs, hypot and the root of complex numbers end in another digit now and then in an ordinary C library than in ours, which is built for processors with fused multiply-add (glibc 2.43 of Ubuntu 26.04 in its form for x86-64-v3); and it builds the three small kernels of `program/kernels` (without them the program is many times slower and gives the same texts). Without a compiler `make.sh` stops with code 3, unless the C library of the system rounds as ours does (it asks for one number); `OTHER_DIGITS=yes` writes the texts all the same, with other last digits. One box takes about a minute on one processor. Lean 4.35.0, Mathlib at commit 56a005855ea1, options `-j 1 -DElab.async=false`; Lean reads nothing but the texts.

## Tested

All 90,056 files, 11,257 boxes, were written by this folder and compared with the published list of SHA-256 sums: every one is the same. Each box was written by the folder's own `make.sh`, in an empty environment under Debian 13 with its own Python 3.13.5 (glibc 2.41) and its compiler gcc 14.2, on AMD processors with AVX-512; the mean was 66 seconds a box on a busy machine.

Before that all files had been written once by the program as it was before the small matrix steps were written out, with the same result; 24 boxes were compared on three kinds of processor (see above) and 46 under Python 3.13.5 or 3.14.4.

## What it reads from outside

Nothing (`INPUTS.tsv`: none).

## What does not repeat to the byte

Nothing known.
