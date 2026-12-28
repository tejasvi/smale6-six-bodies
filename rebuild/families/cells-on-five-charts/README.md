# Certified cells on five charts

33,143 files with one to sixteen packed cells each. A cell is a box in three parameters together with a tube around one root of a system of eleven equations; the numbers of its certificate are packed into one long hexadecimal integer. The theorem `f_k` says that a fast form of the test of the k-th cell, computed by the kernel, answers yes; `ch_k` says the same of the test itself. A theorem of the library concludes from it that at every point of the box the tube holds exactly one root of the equations.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/cells.py -l NAMES OUT PROCESSES      a list of names, one a line; prints the SHA-256 of every text

A name reads `<CK1E3M or S3sCovC>.<set of boxes>.<form>.R<start box>K<sheet>B<number of the group of cells>`. The forms `q`, `p`, `M0` / `M1`, `L0` / `L1`, `I0` / `I1` are the five charts q, p, m, mn, n; the equations of a chart stand in `program/rows_<chart>.py`.

## What the program does

`data/<first name>.<set>.<form>.xz` holds one line a file. For every cell it names

1. the box: centre and half widths (binary fractions, exact),
2. the root at the centre of the box, with six digits,
3. the rounding level (0 to 3),
4. the eleven outer radii of the tube for the real parts, the differences of those for the imaginary parts (0 = equal), the eleven inner radii, as multiples of 2^-64,
5. the numbers of the coefficients whose last digit in the finished file differs from the one computed here, with the difference.

`program/fixed.py` follows the root by Newton steps from the centre of the box to a thousand points around it and takes the Taylor coefficients of the root (degree at most 6) and of the inverse Jacobian (degree at most 2) as Fourier sums. `program/cells.py` rounds them, packs radii, box and coefficients into one integer a cell and writes the Lean text.

The texts are the same byte for byte on every machine: `fixed.py` uses only + - * / and sqrt on 64-bit numbers, each operation rounded by itself, in a fixed order, and no routine of a linear algebra library. The radii come from the search that found the certificates; it ran on several kinds of processors, and their last digits depend on the processor and on the library of that search, therefore they stand in the table.

Every one of the 33,143 files was written once from these tables alone and held against the list of texts: 33,130 have the sum of the list, the other 13 are those with a neutral head (below).

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 and numpy, nothing else. Tried with Python 3.13.5 and numpy 2.2.6, Python 3.14.4 and numpy 2.5.3, on AMD processors with and without AVX-512 and on an Intel processor: the same texts. About one second to read a table and a quarter of a second a cell.

## Compiling

Lean 4.35.0. Options: `CK1E3M` with `--threads=1`, `S3sCovC` with `--threads=1 -DElab.async=false`. A file reads nothing while it is compiled and starts no program. Its imports are `S3sCov.EscFastC.<Q, P, M, L or I>` (the fast form of the test and the proof that it implies the test), `EBF2C.EscG1ChunkV2` (the decoder of the packed cells) and the chart. The thirteen files `S3sCovC.HXL3.*` and `S3sCovC.HXL4.*` have an older layout: the kernel computes the test itself, without the fast form, and one more theorem `ch` puts the cells together.

## Neutral head

In these thirteen files the head comment `/-! .. -/` was made neutral (the same one line, nothing else changed); `names/neutral-heads.tsv` holds the SHA-256 of these texts. Their compiled files differ from ours in this stored comment alone. All other texts have the sum of the list.
