# Boxes at two singular curves: 120 solutions, each enclosed and excluded

A program that writes 7,564 Lean files byte for byte: 1,817 at the first singular curve (`CSR.*`) and 5,747 at the second one (`C2R.*`).
They belong to inputs 24 to 27 of the proof and stand below `CURVE1.G<n>`, `CURVE2.G<n>` and `KLiftMK1b.C2REST.RestOKV1`.

A file has 3.2 million characters, nearly all of them digits; together they are 24 GB. The program computes these digits anew from a table with the
box of each file and approximate solutions in double precision (`data/`, 58 MB). It takes one to three minutes a file on one processor.

## What the files say

Each file proves `piece : PieceC (LeadCoreSU 1)` for one box of chart points `(s, sigma, gamma)` near a curve on which the equations degenerate:
no point `p` of the chart that meets the conditions `D3ASM1.Core.LeadCoreSU 1` has its masses and labels at a point of the box and its pair
`(u2, u3)` in the root tube of the file.

The five equations in the unknowns `x, y, c12, c13, c23` have at most 120 solutions there (the last three unknowns are counted up to their common
sign). The file encloses 120 of them, for all points of the box at once:

1. **the curve and the roots**: at the second curve a tube for `(As, Ts)(s)` (`cu`, `hcu`), at the first one a polynomial for `As(s)` with a radius
   (`dg`, `ae`, `hat`); then a tube for the root `(u2, u3)` in blown-up coordinates (`urM`), and one more for the types of solutions that escape
   to infinity (`urE`, `urV`);
2. **a tube for each class** `n = 0 .. 119` (`cr_n`): five polynomials of degree 6 in the three parameters of the box, five radii, and an
   approximate inverse of the Jacobian. The kernel computes with whole numbers that a solution lies within the radii, at every point of the box
   (`h_n` or `hc_n`);
3. **exclusion** (`hk_n`, `ok_n`): on the whole tube an inequality between two polynomials holds that no solution with a light body allows;
4. **separation** (`hup`): any two tubes are apart in one coordinate, also after the change of sign.

So the 120 solutions are all there are, and none of them fits.

The solutions near a curve fall into eight types, by the powers of `sigma` with which they grow or shrink; for each type the unknowns are divided
by these powers. The head of `program/first_curve.py` and of `program/second_curve.py` gives the charts, the parameters and the types.

## How the numbers come about

| file | what it does |
|---|---|
| `boxes.py` | reads the tables and does the steps for one box |
| `tubes.py` | one tube: follows the solution from the centre to 16^3 points on `abs(z_k) = 1`, takes the polynomial of degree 6 out of a Fourier transform, inverts the Jacobian at the points, rounds all coefficients to multiples of 2^-60, and asks for the radii |
| `engine.c`, `engine.py` | the two inner loops: Newton's method at many points, and the exact test of a tube in whole numbers, step by step as the kernel does it; the radii are the first ones that pass |
| `inverse.c` | the inverses of small complex matrices, digit for digit as the matrix library of the first run gave them |
| `nodes.py` | the equations as lists of additions and multiplications, and their derivatives |
| `first_curve.py`, `second_curve.py` | what belongs to one curve: types, charts, the polynomials of the exclusion |
| `exclusion.py` | looks for the inequality of a class and for the separating coordinates, in the same exact arithmetic |
| `lean_text.py`, `lean_text_first.py` | write the Lean text |
| `make_texts.py` | the names, and the comparison with the published sums |

`data/<curve>_boxes.tsv` has a line for every file: name, name and sum of the older record file that its comment quotes, box, form of the text, and
start and scales of the root tubes. `data/<curve>_starts.txt.xz` has for the 120 classes of every box the type, the scales (powers of two) and the approximate
solution at the centre, in hexadecimal digits. `data/<curve>_programs.json` has the equations of every type and chart. `data/sums.tsv` has the SHA-256 of every file.

Nothing is proved by this program. If a digit is wrong, Lean refuses the file.

## Use

    bash make.sh NAME OUT             one file, for example C2R.R_C2s50Ap2p10, at OUT/C2R/R_C2s50Ap2p10.lean
    bash make.sh @LIST OUT LANES      the names in the file LIST, one a line, LANES of them at a time
    bash make.sh all OUT LANES        all files, 250 to 390 hours on one processor

Every text is held against its SHA-256; one with another sum is named, and the program ends with a fault.

## What it needs

Python 3 with numpy, and a C compiler (`PYTHON=.. CC=.. bash make.sh ..` for others than `python3` and `gcc`); half a gigabyte of memory for each lane. The folder
reads nothing from outside.

The last digits of the coefficients come from double precision, so the order of the operations counts. `engine.c` and `inverse.c` fix it, and give the same
numbers with every compiler option that keeps the rules of IEEE arithmetic (`-ffp-contract=off`, no `-ffast-math`), on processors with a fused
multiply-add. From numpy come only products and sums of complex numbers and the Fourier transform; numpy 2.5.3 and 2.5.5 gave the same digits on AMD and
Intel processors, with and without AVX-512. No setting is needed. A version of numpy that rounds otherwise may give other last digits: such a text is as good for Lean,
but it is not the published one, and `make.sh` says so.

## How it was tested

All 7,564 files were written anew by this folder, in the form in which it lies here, under Linux with Python 3.14.4 and numpy 2.5.3: 2,214 of them on an Intel
processor, the others on AMD processors. Every one has the SHA-256 of the file that was compiled. Three of them were also written in a bare Debian 13 with its
own Python 3.13.5, numpy 2.5.3 and gcc 14.2, with the same result.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof. The files were compiled with `--threads=1 -DElab.async=false --tstack=1048576`.
