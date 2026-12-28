# Pairs of solutions at a fold near a vanishing mass

One program writes 3,449 Lean files `KLiftMK1b..`, 15.3 GB of text out of 67 MB.

## What such a file says

The three masses are m1 = s^2, m2 = (1 - s^2)(1 + s^2 A) / 2 and m3 = (1 - s^2)(1 - s^2 A) / 2; their sum is 1, and at s = 0 the first body has no mass.

**2,941 files `KLiftMK1b.S0F.R..`** Each holds one box of the three real parameters s, A and T, with s between 0 and 1/64, and one root (u2, u3) of two equations over it. Above this root two solutions of the main system come so close to each other, up to a double one at the fold, that no box holds one of them alone. The file describes both together, by the sum S and the product P of one unknown and by two coefficients a, b for each of the four others (the unknown is a + b t, where t runs through the two roots of t^2 = S t - P). These ten numbers stay regular through the fold. In the file stand

* `bx` and `rr`: the box, and the root (u2, u3) as polynomials in the parameters, with radii and an approximate inverse of the derivative;
* `pc`, `pr` and `pY`: the ten numbers as polynomials, their radii, and the approximate inverse, 10 x 10 polynomials;
* `kp`: the program of the test that excludes both solutions.

Lean's kernel computes the check `s0fOK rec = true` in whole numbers. Then `sound` says: at every point of the box with s different from 0 there are the root and the pair; the pair counts as one class of weight 2 (the double solution at the fold counts twice); all other solutions together weigh at most 120 less the weight of the pair; and both solutions of the pair pass the excluding test.

**477 files `KLiftMK1b.LnHd.S0S_..`** Each holds a box beside these, its root and one, two or three single solutions, every one with a size test (`lnHdOK`) that excludes it.

**31 short files** `KLiftMK1b.L931..`, `KLiftMK1b.L931M..` and `KLiftMK1b.C2H.Hw3V1`: polynomial identities and the steps of a few small programs, one lemma for each.

All of them belong to input 25.

## Use

    bash make.sh KLiftMK1b.S0F.R1x03xc110x113xL3x1x001s0 OUT      one file, some 1.5 seconds
    bash make.sh @LIST OUT 16                                       all modules named in the file LIST (one a line), 16 processes side by side
    bash make.sh all OUT 64                                         all files, 15.3 GB

Needed: Python 3.8 or newer without any package, and `zstd`. Nothing outside the folder is read.

## How the texts come about

A long polynomial with whole coefficients stands in these files as one number, a_0 + a_1 2^184 + a_2 2^368 + .., written with up to 56,170 decimal digits. This makes a file 5.2 MB long, though at most 84 of the 1,015 places are used and a coefficient has 65 binary digits at the most; no packing program sees this in the decimal digits. `data/pairs_*.book.xz` holds only the coefficients, 20 KB a file; `program/print_texts.py` puts the numbers together again and writes them with their decimal digits. The head of the program explains the form of the tables. The 478 short files whose numbers are written in hexadecimal digits, or that have none, lie as they are in `data/short_files.tar.zst`.

The program computes no solution anew: the polynomials are those of the first run.

## Same bytes

Every one of the 3,449 files was written once by this folder, in 340 calls of `make.sh`, and has the SHA-256 of `TEXTS.tsv.zst`; all of them together took 1.7 processor hours. The program holds every text against this list before it writes it; with one changed bit in a table, or with another sum in the list, it says so, writes nothing and ends with code 1 (both tried). A text does not depend on the processor or on the version of Python, because only whole numbers are used. 40 files, by lot and of every kind of name, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4 and on Intel Sapphire Rapids.

2,971 of the sums are those of the list of the Lean sources. In the other 478 files (all `LnHd` and `C2H.Hw3V1`) a few words were taken out of the comment `/-! .. -/` at the head, nothing else. Lean stores this comment, so these files and their compiled files have other sums than the list. `data/new_sums.tsv` gives for each of them the sum of the published text and the sum of the text as this folder writes it.

## Lean

Lean 4.35.0, options `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files.
