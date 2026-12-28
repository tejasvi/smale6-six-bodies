# Own-root records of the cells of the neck boxes

14,042 Lean files of the family `N3BOwnR`, 102 GB of text (3.5 MB in the middle, the largest 189 MB). 14,030 of them come out of a program of 51 KB and a table of 2.1 MB, byte for byte. The other 12, from an earlier list with other boxes, go out as texts (`texts.list`).

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have 120 solutions (x, y, h12, h13, h23). The records of the whole boxes (`N3BRecs`, another package) hold a tube around one root and tubes around the solutions over the box. Where such a tube is too wide, the box is cut in half k times in each direction, and a smaller tube is made for one of the parts, a **cell**.

A file here belongs to one box and one root and holds such records for some of its cells. For each record there is one namespace, `k2_0_3_1__o6w` for instance:

| name | content |
|---|---|
| `bx` | the cell |
| `rl` (in records of degree 10 also `rl6`) | a tube around the root over this cell alone: centres (polynomials in the three parameters), radii, an approximate inverse of the matrix of derivatives |
| `own_ok`, `hrC` | the kernel computes the test `N3BQ.rootOKq` for it; so there is a root certificate, `N3BQ.RootCert` |
| `c0`, `c1`, .. and `cls_0`, .. | for each solution named the numbers of a tube around it, and its test `classOK` (or `classOK10`) |
| `w0`, .. and `row_0`, .. | for each two tubes a number that says why they are disjoint, and the test of it |
| `crec_ok` | all of this together: `N3B.Child.crecOK` (or `D3PTM.N3B.crecOK10`) |

Which solutions are excluded, and that the root of a cell is the root of the whole box, is shown in the folders `own-root-records-kill-tests-as-texts` (`N3BOwnKS`) and `links-of-own-root-records` (`N3BOwnL`).

## Use

    bash make.sh N3BOwnR.N3B_s23o128_r1_003.s23o128_r1_b43272 OUT

writes OUT/N3BOwnR/N3B_s23o128_r1_003/s23o128_r1_b43272.lean. It needs a C compiler, a processor with AVX2, and Python 3 with numpy, mpmath, python-flint and gmpy2. CC=... and PYTHON=... name others than gcc and python3. Memory: about 220 MB.

Time on a free processor: 3 seconds for the start values of the box, 0.2 seconds a cell, about 0.5 seconds a tube of degree 6 and 6 seconds a tube of degree 10. That makes 3 minutes for a file in the middle and up to 4 hours for the largest one.

    python3 -B program/cells.py LIBRARIES OUT MODULE MODULE ...

writes several files; LIBRARIES is a folder with newton.so, exact6.so and exact10.so. make.sh shows how they are compiled and which settings the environment needs.

## What is in the folder

- program/start_values.py: all solutions in the middle of the box, with 200 digits, from one polynomial in seven variables (data/polynomial.txt.xz, 81,203 terms) and a norm of degree 120
- program/newton.c: Newton steps for many points at once, plain double operations in a fixed order
- program/equations.py: the two equations of the root and the five others
- program/exact.py and exact.c: the test for a tube in whole numbers, the same integers as in the Lean check, for polynomials of degree 6 and 10
- program/cells.py: the start values carried to the middle of a cell (384 Newton steps along a line), centres and inverses (discrete Fourier transform over 16 x 16 x 16 points, or 32 x 32 x 32 for degree 10), the witnesses, the text
- data/records.tsv.xz: for each file its records in their order, each with the numbers of its solutions, 1,401,000 records and 2,895,000 tubes in all; for the 251 files that only join their parts the number of parts and the SHA-256 of the text before it was cut
- samples/: two texts as make.sh writes them, one with records of degree 10

Nothing outside the folder is read.

## The name

`N3BOwnR.N3B_s17o128_r1_002.s17o128_r1_b43264.q3` is slab 17/128, root 1, list 002, box 43264, part 3. The slab k/128 means s from (k - 1)/128 to (k + 1)/128. The roots are numbered 0 to 3 by |u2|. With 43264 - 40000 = 64 i + j the box is A from i/8 - 8 to (i + 1)/8 - 8 and Tau from j/4 to (j + 1)/4. The number of the list says nothing about the numbers. A file that was too long was cut into parts between two records; the module without `.q` imports them.

A record `k2_0_3_1__o6w` belongs to the cell (0, 3, 1) of the box cut twice in each direction (into 4 x 4 x 4). Then come `o6` or `o10`, the degree, and letters that tell which run made it; they have no meaning for the numbers.

## Versions and what repeats

The texts come out byte for byte with Python 3.13.5, numpy 2.5.5, mpmath 1.3.0, python-flint 0.9.0 and gmpy2 2.3.2, on AMD processors (Zen 4) and Intel processors (Sapphire Rapids). The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that. Without these settings the statements stay the same and only last digits change.

## How it was tested

The program has written 103 whole files again, 54 on an AMD processor and 49 on an Intel processor, with records of both degrees and with files that were cut into parts: every one has the published SHA-256. For all 14,030 files the frame (names, order of the records, imports, comments) was compared with the published text. Later tests, in a bare Debian 13 and on Intel processors, wrote some 300 more files, all right. A faster form of the program, which is not in the package, has written all 14,030, every one with the published SHA-256. Because the program of this folder was not run over all of them, the texts of the 14,030 files go out as well, in `own-root-records-first-kind-as-texts`.

## What Lean reads while it compiles such a file

Only the imported modules `D3PTMN3BRec_v1`, `N3BComposeV1`, `N3BChildRecDefsV1`, `N3BRec10DefsV1` and `N3BRootQV1`. No data file. Our files were compiled with one thread and `-DElab.async=false`; on 160 files of harder boxes one file took 20 minutes in the middle and up to 16 GiB of memory.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it. These lines stay as they are, so every text has the published SHA-256.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 14,042 files 12 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
