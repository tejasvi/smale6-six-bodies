# Light records of the far part of input 25, from starting points

One program for 139,176 Lean files: `NPAMMF2E`, `NPAMMF2Y`, `NPAMMF2C`, `NPAMMF2P`, 17,397 boxes of eight files. `bash make.sh MODULE OUT` writes all eight files of the box to which MODULE belongs, byte for byte as they were compiled.

## What the files say

A box is a range of three real parameters (`w`, `q`, `s` in the chart C18F, `p`, `q`, `q_c` in the chart C0F). On it the equations have 120 classes of solutions.

* `L0` .. `L4`: 24 records each. A record is one integer that packs centres, polynomials of degree three in the parameters, an approximate inverse with its derivatives, and radii of seven complex unknowns. The kernel evaluates one test a record: for every parameter of the box the solution lies inside its discs, the discs lie in the stated rectangles, and one quantity keeps a sign that excludes the solution.
* `LU`: the boxes of the parameters and the expressions of the outer masses. `UD`: the tube of the outer masses over the box, a record of order four with one unknown.
* `Piece`: every class is excluded and any two classes are different (7,140 pairs); together: no point of the chart `LeadCoreS 1` (`LeadCoreSU 1` in the boxes with `_PM_` in their name) with its parameters in the box has its pair (`u2`, `u3`) in the tube of the box, the one of `UD` (`RGK1.D3G.PieceC`). Points over the box with another pair belong to other pieces. Its first comment states the box.

## Where the numbers come from

`data/starts.jsonl.zst` holds for each starting point the 120 solutions at one parameter value, as found by the search. `data/cells.tsv.zst` holds for every box: package, name, starting point, the six ends, setting, edition, padding. The program follows the 120 solutions from there to the middle of the box by Newton's method, computes the derivatives, inverse and radii, and tests everything in exact integers. The remaining files of `data/` are the equations and the tables of tests as Lean prints them, and three Lean files of the library, without their comments, from which tables are read.

## The last digits are the same on every processor

For small linear systems, inverses and products numpy (OpenBLAS) takes other routines on a processor with AVX-512 than on one without, and these round differently. The texts were made on two kinds of processor; the letter in `cells.tsv.zst` says which: A = with AVX-512, H = with AVX2 only. `program/kernels/small_steps.c` writes out the steps of these routines one by one, for both kinds; `make.sh` compiles it, and without a compiler `program/small_steps.py` takes the same steps in plain Python. So the letter decides and not the processor: any x86-64 processor with a fused multiply-add (since about 2013) gives every text with its published sum. Shown on 48 boxes drawn by lot, 24 of each letter: written on an Intel processor with AVX-512, and once more with AVX-512 switched off for numpy and its library, all 384 files have the SHA-256 of the list both times.

## Versions and time

Python 3.12 or later (tried: 3.14.4 and Debian 13's 3.13.5), numpy 2.5.3, mpmath, zstd, and a C compiler (cc, gcc or clang). The compiler does two things in `make.sh`: it builds `program/same_digits.c`, which is laid in front of the C library, because abs, hypot and the root of complex numbers end in another digit now and then in an ordinary C library than in ours, which is built for processors with fused multiply-add (glibc 2.43 of Ubuntu 26.04 in its form for x86-64-v3); and it builds the two small integer kernels of `program/kernels` (without them the program is many times slower and gives the same texts). Without a compiler `make.sh` stops with code 3, unless the C library of the system rounds as ours does (it asks for one number); `OTHER_DIGITS=yes` writes the text all the same, with other last digits. Python adds its own complex numbers with a correction only since 3.14; `program/npa_utube_v1.py` does it itself, so every version gives the same sums. One box takes one to two minutes on one processor. Lean 4.35.0, Mathlib at commit 56a005855ea1; Lean reads nothing but the texts.

## Tested

All 17,397 boxes, 139,176 files, have been written anew and held against the list: every file has its SHA-256, no comparison met an exception.

* 15,859 boxes (126,872 files) were written by the programs and tables of this folder, box after box by its own `make.sh`, in an empty environment under Debian 13 with its own Python 3.13.5 (glibc 2.41) and its compiler gcc 14.2, on AMD processors with AVX-512. (Afterwards one line of `make.sh` was changed, the question it asks on a system without a compiler.)
* The other 1,538 boxes (12,304 files) were written before, on processors of the same kind; for most of them numpy's own library was used in the setting that the letter names, before its steps were written out.
* 48 boxes, 384 files, were compared once more with the steps written out, and 14 boxes under Python 3.14.4 too, see above: the same bytes.

## What it reads from outside

Nothing (`INPUTS.tsv`: none).

## What does not repeat to the byte

Nothing known.
