# Records in two other charts

3,412 Lean files of the family `N3BOwnUA`, 6.6 GB of text (1.9 MB a file on average), out of a program of 60 KB and a table of 82 KB, byte for byte. They are used by the theorem `NPSOWN1.NPSClosedV1` (inputs 24 to 27) on one region of the parameters.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have 120 solutions (x, y, h12, h13, h23). A record belongs to a **cell**, one part of a box, and to one root. It holds the root over the cell and tubes: each tube encloses one solution of the five equations over the whole cell. Most records of these boxes (`N3BOwnR`, `N3BRecs`, in other packages) use the unknowns x, y, h12, h13, h23. That does not work near places where x runs away or goes to zero. The records here use another first unknown: X = u2 x (chart x, names ending in `__u2c1`) or its inverse V = 1/(u2 x) (chart v, names ending in `__u2v1`, `__u2v2`, `__u2v4`). program/equations.py has the equations in all three charts.

For each record there is one namespace, `k1_0_2_1__u2c1` for instance:

| name | content |
|---|---|
| `bc`, `rl` | the cell and the tube around the root over it: centres (polynomials in the three parameters) and radii |
| `cn`, `hn`, `kk`, `sub_ok`, `trans_ok` | the map from the cell to the box: the cell lies in the box, and the root is the root of the box carried over |
| `q0`, `a0`, `t0`, `p0`, .. | for each solution the numbers of its tube (`q`: powers of two, centres, radii, an approximate inverse of the matrix of derivatives), the inequalities that exclude it (`a`), and both put together |
| `uc_0`, .. or `vc_0`, .. | the kernel computes the test of one tube: it holds exactly one solution, and the inequalities hold on it |
| `ulb_ok` | a limit for the size of u2 over the cell, which the whole-number arithmetic of the tests needs |
| `disj_ok`, `caux_ok` | any two tubes are disjoint, also when the last three unknowns of one of them change their signs |
| `uk_ok`, `vk_ok` | all of this together: `U2CL1.U2K2.ukRecOK` or `U2CL1.U2VF.vkRecOK` |
| `crossu_..`, `crossvu_..` | the tubes of two records that share a cell are disjoint in the same sense |

## Use

    bash make.sh N3BOwnUA.N3B_s17o128_r1_000.s17o128_r1_b42693 OUT

writes OUT/N3BOwnUA/N3B_s17o128_r1_000/s17o128_r1_b42693.lean. It needs a C compiler, a processor with AVX2, and Python 3 with numpy, mpmath and python-flint. CC=... and PYTHON=... name others than gcc and python3. A tube takes 0.1 seconds on a free processor, the start of a file a second. The largest files take some minutes, all 3,412 files together less than 20 processor-hours. Memory: about 110 MB.

    python3 -B program/write_text.py LIBRARIES OUT MODULE MODULE ...

writes several files; LIBRARIES is a folder with newton.so and exact.so. make.sh shows how they are compiled and which settings the environment needs.

## How a file comes out

data/records.tsv.xz has one line for a file: its records in their order, each with its cell, its chart, the numbers of its solutions, a letter for the inequality that excludes each of them, and the small codes that say why two tubes are disjoint. program/texts.py explains the line and writes the text around the numbers. The numbers are computed:

1. Start: all 120 solutions in the middle of the box, with 200 digits, from one polynomial in seven variables (data/polynomial.txt.xz, 81,203 terms) and a norm of degree 120, then rounded to double numbers (start_values.py).
2. 24 Newton steps along the segment to the middle of the cell.
3. In the chart of the record from the middle of the cell to the 16 x 16 x 16 points with |z| = 1: 33 steps outward, four Newton steps each. A discrete Fourier transform gives the centres; the inverse matrices at the same points give the polynomials of the inverse. All coefficients are rounded to multiples of 2^-60 and packed.
4. The powers of two that bring the matrix near 1 come from the solution in the middle of the whole box.
5. The radii: the same whole numbers as in the Lean check, widened until the test passes (exact.py, exact.c).
6. The tube around the root of the whole box is carried to the cell in whole numbers.

## What is in the folder

- program/: equations.py, the equations with their derivatives, for double numbers and for the exact test; tubes.py, steps 2 to 6; newton.c, Newton steps for many points at once, plain double operations in a fixed order; exact.py and exact.c, the exact test; start_values.py, step 1; texts.py and write_text.py, the files
- data/: the table of the records and the polynomial
- samples/: two texts as make.sh writes them, one with records in both charts and theorems about two records

Nothing outside the folder is read.

## The name

`N3BOwnUA.N3B_s25o128_r1_003.s25o128_r1_b43332` is slab 25/128, root 1, list 003, box 43332. The slab k/128 means s from (k - 1)/128 to (k + 1)/128. The roots are numbered 0 to 3 by |u2|. With 43332 - 40000 = 64 i + j the box is A from i/8 - 8 to (i + 1)/8 - 8 and Tau from j/4 to (j + 1)/4. The number of the list says nothing about the numbers. A name with `.q` and a number at the end is a part of a file that was too long; the module without `.q` imports all its parts. A record `k1_0_2_1__u2c1` belongs to the cell (0, 2, 1) of the box cut once in each direction.

## Versions and what repeats

The texts come out byte for byte with Python 3.14.4, numpy 2.5.3, mpmath 1.3.0 and python-flint 0.9.0 and with Python 3.13.5 and numpy 2.5.5, on AMD processors (Zen 4) and Intel processors (Sapphire Rapids). The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that. Without these settings the statements stay the same and only last digits change. The program checks this at its start with a few matrices and transforms: where numpy gives other last digits, it says so and ends with code 3.

## How it was tested

The program has written all 3,412 files on December 27, 2026, on AMD processors with Python 3.14.4 and numpy 2.5.3, 6.6 GB of text: every one has the published SHA-256. A part of them, 191 files drawn at random, was written once more on Intel processors with Python 3.13.5 and numpy 2.5.5, and 29 files in a bare Debian 13 with gcc 14.2, all with the same sums.

## What Lean reads while it compiles such a file

Only the imported modules: `U2CL1.U2CK2RecV1`, `N3BChildKDefsV1`, `N3BRegionMaskV1`, the module `N3BRecs` of the same box, in files with records in chart v also `U2CL1.U2VFamV1` and `N3BVSearchV1`. No data file. Our files were compiled with one thread and `-DElab.async=false`. On 19 files of harder boxes one file took 3 minutes in the middle and 44 minutes at most, and up to 9 GiB of memory.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it at the time. These lines stay as they are, so every text has the published SHA-256.
