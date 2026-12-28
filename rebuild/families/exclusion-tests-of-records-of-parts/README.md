# Exclusion tests for the records of parts

9,791 Lean files of the family `N3BOwnMK`, 2.3 GB of text (91 tubes a file in the middle). 9,787 of them come out of a program of 60 KB and a table of 0.55 MB, byte for byte. The other four, for boxes of an earlier list, go out as texts in the folder `own-root-records-merged-cells-as-texts`. The files are used by the theorem `NPSOWN1.NPSClosedV1` (inputs 24 to 27) on one region of the parameters.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have 120 solutions (x, y, h12, h13, h23). The files `N3BOwnMB` (folder `records-of-parts-of-the-neck-boxes`) hold records for parts of a box: the root of the box carried over to the part, and tubes around some of the solutions. A file `N3BOwnMK` shows for the records of one box that the solutions in their tubes are excluded, one block for each record. For a tube two numbers are formed, N = m1 + m2 u2^2 x + m3 u3^2 y and L = m2 x h12^3 (u2^2 - x^2/u2^2) + m3 y h13^3 (u3^2 - y^2/u3^2), and four more if they do not decide.

| name | content |
|---|---|
| `sdl`, `sd` | approximate inverses of u2^2 and u3^2 over the part |
| `ms` | which test excludes the solution, for each tube: 0 means 9 abs(L) > abs(N), 1 means abs(N) > 10 abs(L), 2 that N/L is not real; program/kills.py says what the others mean |
| `ls` | the certified lower bounds the test needs, in units of 2^-60 |
| `kill_all` | the kernel computes the test for all tubes of the record |
| `kill_get` | the answer for each tube |

The records for which one of the solutions is excluded by none of these tests are left out; the comment at the top of the file names them.

## Use

    bash make.sh N3BOwnMK.N3B_s17o128_r1_000.s17o128_r1_b42693 OUT

writes OUT/N3BOwnMK/N3B_s17o128_r1_000/s17o128_r1_b42693.lean. It needs a C compiler, a processor with AVX2, and Python 3 with numpy, mpmath and python-flint. CC=... and PYTHON=... name others than gcc and python3. A tube takes 0.1 seconds on a free processor, the start of a file a second, so a file in the middle takes about ten seconds and the largest one two minutes; all 9,787 files together took 46 processor-hours on a busy machine. Memory: about 80 MB.

    python3 -B program/write_text.py LIBRARIES OUT MODULE MODULE ...

writes several files; LIBRARIES is a folder with newton.so and exact.so. make.sh shows how they are compiled and which settings the environment needs.

## How a file comes out

The tests are done in whole numbers, and the numbers of a file follow from those of the records. So the program computes the records first, as they stand in `N3BOwnMB`:

1. Start: all 120 solutions in the middle of the box, with 200 digits, from one polynomial in seven variables (data/polynomial.txt.xz, 81,203 terms) and a norm of degree 120, then rounded to double numbers (start_values.py).
2. 24 Newton steps along the segment to the middle of the part.
3. From there to the 16 x 16 x 16 points with |z| = 1: 33 steps outward, four Newton steps each. A discrete Fourier transform gives the centres; the inverse matrices at the same points give the polynomials of the inverse. All coefficients are rounded to multiples of 2^-60.
4. The radii: the same whole numbers as in the Lean check of the record, widened until the test passes (exact.py, exact.c). The tube around the root of the whole box is carried to the part in whole numbers.
5. The tests, one after the other until one holds (kills.py), with the same rounding as in Lean.

## What is in the folder

- program/: equations.py, the equations with their derivatives; tubes.py, steps 2 to 4; newton.c, Newton steps for many points at once, plain double operations in a fixed order; exact.py and exact.c, the arithmetic in whole numbers; start_values.py, step 1; kills.py, step 5 and the text; write_text.py, the main program
- data/records.tsv.xz: for each box its parts in their order, `k1_0_2_1=60,70` = the tubes around the solutions 60 and 70 over the part (0, 2, 1) of the box cut once in each direction; a part without numbers is left out in the file
- data/polynomial.txt.xz
- samples/: two texts as make.sh writes them, one with records left out

Nothing outside the folder is read.

## The name

`N3BOwnMK.N3B_s23o128_r2_009.s23o128_r2_b44494` is slab 23/128, root 2, list 009, box 44494. The slab k/128 means s from (k - 1)/128 to (k + 1)/128. The roots are numbered 0 to 3 by |u2|. With 44494 - 40000 = 64 i + j the box is A from i/8 - 8 to (i + 1)/8 - 8 and Tau from j/4 to (j + 1)/4. The number of the list says nothing about the numbers.

## Versions and what repeats

The texts come out byte for byte with Python 3.14.4, numpy 2.5.3, mpmath 1.3.0 and python-flint 0.9.0 and with Python 3.13.5 and numpy 2.5.5, on AMD processors (Zen 4 and Zen 5) and Intel processors (Sapphire Rapids). The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that. Without these settings the statements stay the same and only last digits change. The program checks this at its start with a few matrices and transforms: where numpy gives other last digits, it says so and ends with code 3.

## How it was tested

The program has written all 9,787 files on December 27, 2026, on AMD processors with Python 3.14.4 and numpy 2.5.3: every one has the published SHA-256. 400 of them, drawn at random, were written once more on Intel processors with Python 3.13.5 and numpy 2.5.5, and 30 in a bare Debian 13 with gcc 14.2, all with the same sums.

## What Lean reads while it compiles such a file

Only the imported modules `NPCORE1.N3KillV4` and `N3BOwnMB` of the same box. No data file. Our files were compiled with one thread and `-DElab.async=false`; on files of harder boxes one file took 2 minutes in the middle.

## The stored heads

The comment at the top of a file names the program that wrote it at the time. These lines stay as they are, so every text has the published SHA-256.
