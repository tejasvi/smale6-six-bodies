# Leaves with forms of the first and of the second order

A program with its tables. It writes 62,634 Lean files of input 3, 7.2 GB, byte for byte but for comments in 41,647 of them (see below); the tables take 59 MB.

| names | files | what they are |
|---|---|---|
| `HD45.AT.R..` | 12,564 | the numbers of a leaf, in forms of the second order (`atoms`) |
| `CNT.R<row>.<leaf>` | 14,520 | the same in forms of the first order (912 of them of the second), with inequalities that follow (`leaf`) |
| `HD45.ZQ.R..` | 27,084 | tests on twelve of these numbers (`leafS0` to `leafS3`) |
| `HD45.P.R<row>S0`, `CNT.R<row>.S0` | 2,683 | the certificates of the leaves of a row |
| `HD45.P.R<row>Ref0`, `CNT.R<row>.Ref0` | 2,683 | the leaves cover the row (`cover`) |
| `HD45.P.R<row>D45`, `..D45N` | 2,732 | the conclusion for the row (`hD`) |
| `HD45.ZQ.S..`, `SK..`, `SF..`, `SCF..`, `SKF..` | 368 | the pieces of the range of r with their coefficients |

The last three kinds stand in the tables as they are.

## What the files say

The proof looks at four of the six bodies that stay together at an end of a curve of configurations (a block), and at the two others. A row belongs to one certificate: a box of two mass ratios r2, r3, and
over this box an enclosure of the six unknowns of one solution of the equations of the block.

`hD` for a row: `RG.RestBoxKillAll (d45SetW (certSet c s))`: no end of a curve of configurations has its point in this set, that is: its block belongs to the certificate, its last number r is real with
1/19 <= r <= 1, and D4_5 = D0_5. The definition of `RG.RestBoxKillAll` says of which ends it speaks (the case that the proof calls (B)) and which it leaves out: `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`; other
theorems of the proof treat them.

The way there: the box of the row is cut into leaves, each with a certificate of its own (`S0`). For a leaf twelve numbers are computed that depend on the block alone (`CNT.T.LF2.atR`), by way of a system of five linear equations with five right
sides. All of them are written as forms: a centre, two slopes along the two mass ratios, in the second order also three products and noise terms, and a radius. `atoms`: for all mass ratios in the leaf and all unknowns within the
certificate the twelve numbers lie in the written forms `atL`. The kernel does not trust the digits: it computes every step again in exact fractions and checks that the result lies in the written form
(`checkA`, `checkMA`, `kOKL`, `checkBCL` and the like). `leafS0` .. `leafS3` (`HD45.LP.IntCert`): for all numbers in these forms, for all r with 1/19 <= r < 1 and for each of four cases of signs one of three conditions holds (`LeafCert`), and out of
these follows `hD`.

Whether the numbers are right is decided by Lean alone; nothing is proved by this program.

## What the program does

`data/part_NNN.xz` keep every text in a short form, `data/records.xz` has 54 whole numbers for each of the 27,084 leaves: its box, and centre, slopes and radii of the six unknowns, in units of 2^-80.

* `program/leaves.py` computes all other numbers of a leaf, some 1,000 to 7,000 of them with up to 40 digits, in the order in which they were computed for the proof: the sixteen numbers of the block, the system,
  weights, a near inverse, five solutions with their error bounds, the twelve numbers, and products of them. It works with 40, 60 or 90 decimal places (the way of each leaf stands beside its numbers); centres and slopes are then
  rounded to 2^-100. The radii have all digits of the calculation, so they depend on every single rounding, and all of them come out.
* `program/packed.py`: the 36,327 certificates in the files `S0`. The solution at the middle of the box is computed with some 75 places (`program/roots.cpp`), and with it the inverse of the matrix of derivatives and its two slopes, which had been
  computed in double precision and are repeated step by step (`small_steps.h`, `matrix_steps.h`). The radii, and the last digits of the slopes, stand in the short form.
* What a file says besides (which test for which piece of the range of r, margins, names) stands in the short form as it is; it comes from searches that are not in this folder.

The texts are the same on every machine with AVX2 and fused multiplication (most since about 2013): the arithmetic of mpmath is done in whole numbers, and in the steps in double precision each operation is rounded by itself (`-ffp-contract=off`).
Without these instructions the powers (`pow`) of the C library have another last digit in a few cases; then 23 of the 2,683 files `S0` come out with another sum, and `make.sh` says so. No other file depends on the processor.

## Use

    bash make.sh HD45.AT.R06589L010 OUT
    bash make.sh check OUT 8

`python3` (3.8 or newer) with mpmath 1.3.0 (`pip install mpmath==1.3.0`; `PYTHON=..` names another python), `g++` and the GMP library with its header (package libgmp-dev). A leaf takes a third of a second to one second and a half; all files together some ten hours of processor time. The program
reads nothing outside this folder.

Result of `check`: 62,634 files, every sum right (Python 3.14.4, mpmath 1.3.0, gcc 15, GMP 6.3).

## Comments that were cleaned (neutral head)

`data/new_sums.tsv.xz` names 41,647 files whose comments were cleaned after the proof was compiled (names of places and notes of our own work); the number of lines is the same and the code is untouched. Its fields: module, SHA-256 of the published
text, SHA-256 of the text as it is written here. All others have the sum of the published list. The comments at the head of the files name the programs that printed them and their makers; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program. Lean 4.35.0 with `-DElab.async=false`; whether every file was compiled with one thread was not collected.
