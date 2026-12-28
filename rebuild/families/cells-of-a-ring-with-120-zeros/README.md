# Cells of a ring with 120 zeros

The packages `P1L` (145,790 files) and `P74L` (976 files). A part of the proof runs over a ring of small boxes (*cells*) in three real parameters `s`, `A`, `Tau` of the masses. Over each of the 5,440 cells of `P1L` all 120 solutions of the equations are followed as functions of the parameters, kept apart from each other, and each is excluded by an inequality. They stand below `NPCOWN1.FILL.StageNPCV13` in input 25; `P74L` stands below `X12HD.Dg39_3a521155` in input 3.

This folder is a program for the 92,998 files that hold nearly all the numbers, `P1L.ChildBL.<cell>.<leaf>` (92,568) and those of the files `P1L.ChildB.<cell>` that hold the leaves of a cell themselves (430, listed in `names/cells_with_records.list`). The other 53,753 files go as texts (`texts.list`).

## How it is called

First put the 66 tables `data/part-000.b7.zst` to `data/part-065.b7.zst` into `data/`: together they are too large for this folder (3.9 GB). `DATA.tsv` gives length and SHA-256 of each and says where it lies; `data/part-005.b7.zst`, which the samples need, is here. Then

    bash make.sh P1L.ChildBL.N3G_s3o128_r1.g_s3_a19_t7_r1__s2_0_0_0.k2_1_2_0 OUT

writes `OUT/P1L/ChildBL/N3G_s3o128_r1/g_s3_a19_t7_r1__s2_0_0_0/k2_1_2_0.lean`; only the one table that holds this file is read (`data/index.tsv` says which). It needs a C++ compiler (`g++` or `clang++`, C++17) and the command `zstd`, no library, and nothing from outside this folder. Compiling takes some seconds, a file about half a second, the largest (30 MB) six seconds. Many files at once: compile `program/childrec.cpp` (the line stands in `make.sh`) and call `childrec write data OUT MODULE MODULE ..`, or `childrec write data OUT part:003` for all files of `data/part-003.b7.zst`, one process for each part; with `-` in place of `OUT` it prints only name and SHA-256. A record (see below) takes about 5 milliseconds.

## What a file says

The cell is cut into eighths, again and again, where a test needs it; `<leaf>` is `k<depth>_<i>_<j>_<k>`. A file `ChildBL` holds the certificates (*records*) of some of the 120 solutions over one such leaf:

* `bx`: centre and half width of the leaf in `s`, `A`, `Tau`, as integers in units of 2^-60 (so are all numbers below);
* `rl`: two complex numbers `u2`, `u3` that belong to the cell, as polynomials in the parameters, with radii (a leaf whose name ends in `w` has a pair of its own, `rl6`, with a test of its own);
* `c0`, `c1`, ..: one solution each. Its five complex unknowns are polynomials of degree 6 (or 10) in the three parameters, 84 (or 286) coefficients each; then come five radii, an approximate inverse of the Jacobian (25 complex polynomials of degree 2, sometimes higher), scale factors, and discs that contain the values;
* `w0`, `w1`, ..: for any two of them the number of a coordinate in which their discs are apart.

The theorems are evaluations by Lean's kernel: `cls_<i>` that tube `i` passes Krawczyk's test with polynomials (at every point of the leaf it holds a solution, and only one), `row_<i>` that the tubes are apart, `crec_ok` puts both together. The other kinds: `RecQ` the two numbers `u2`, `u3` over the whole cell; `ChildB` all leaves of a cell; `ChildXB` that a leaf fits to its cell and that tubes of different leaves are apart; `KillCL`, `KillC` the inequality that excludes each tube; `RegQ` the regions of the cell with the tubes in each; `VRec` the last few of the 120 solutions in another form; `Reg120` that each region has 120 tubes that are apart, all excluded.

## Where the numbers come from, and how the program has them

The certificates were computed once in double precision: the solution was followed by Newton's method from the middle of the box to a torus of 16 x 16 x 16 points around it, and the polynomials were read off by a Fourier transform. So the numbers are the Taylor coefficients of the solutions and of the inverse, plus rounding noise in the last digits, which depends on every single step of that calculation. The program computes the exact coefficients anew (`series.h`: power series in three variables, each number a sum of two doubles, only the four operations of IEEE 754 and the square root in a fixed order; `system.h`: the equations as straight-line programs) and adds the noise, which is kept in `data/part-*.b7.zst`. The same calculation gives the same bits on every machine and with every compiler, as long as it is compiled with `-ffp-contract=off` and without `-ffast-math`.

Kept are, for each solution over each leaf, a rough zero, the radii and the noise, about 751 bytes in place of some 23,000 characters. The noise is not independent: most of it stems from the rounding errors in `u2`, `u3` and in expressions of the parameters alone, which all records of a file share. `record.h` estimates these common errors from record to record and stores only what they do not explain (`coder.h`, an arithmetic coder for numbers of known mean and spread; `table7.h`, the table as bytes of seven bits). Everything else in a file is computed: scale and form of the numbers, the discs, and the coordinate in which two tubes are apart.

`childrec keep` is the way back, from texts to `data`; it was used once, and it kept a file only when the program gave the same text again. Afterwards all 92,998 files were written out of this folder once: every one had the published SHA-256.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. While Lean compiles these files it reads nothing but the imported files and starts no program. The program was tried with g++ 15 at `-O0`, `-O2` and `-O3`, with and without AVX2 and AVX-512: the same bytes.
