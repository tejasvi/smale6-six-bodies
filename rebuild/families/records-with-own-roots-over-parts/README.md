# Records of parts of boxes with roots of their own

3,453 Lean files, 20 GB of text, out of a program of 70 KB and frames of 14 MB. No number of a tube is stored: they are all computed anew.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have up to 120 solutions (x, y, h12, h13, h23). The files `NPCG2Recs` in the folder `records-of-parts-of-the-neck-boxes` are the records of whole boxes: a tube around a root and a tube around each solution.

For some solutions of such a box the tube over the whole box is missing, or it is too thick for what the proof needs. A file of this folder, `NPCG2ChildH.N3C12_<list>.<box>`, belongs to one of these boxes. It has records for the whole box (`k0_0_0_0`) and for parts of it (`k1_0_1_0` = the box is cut once in half in each direction, the part has the numbers 0, 1, 0; `k2_..` = cut twice, `k3_..` = three times), in most files both. In 95 files a part of the first cut has two records, `k1_a_b_c_f0` and `k1_a_b_c_f1` (757 parts): the same box, its tubes shared out over the two. Each record has a root tube of its own, inside that of the record of the whole box, and the tubes of a few solutions above it. The kernel computes on the numbers of each record

- `root_ok`: the test for the root tube (`rootHB` of the module `N3SHARP.RecHV1`: Krawczyk's method, the values of the equations at the centres taken with all terms up to degree 10);
- `cls_0`, `cls_1`, ..: the same test for the tube of each solution (`classHB`, or `classXB`, which tries sharper forms first);
- `sub_ok`, `own_in`: the part lies in the box of `NPCG2Recs`, and the root tube lies in the root tube of that record;
- `kill_c` (or `kc0`, `kc1`, .. one by one): for each tube an exclusion tree (`killH`: a mode for the whole part, or halvings of it);
- `disj_ok`, `caux_ok`: the tubes of the record are pairwise distinct (`sep` alone when there is only one); `xP`: they are distinct from the tubes of `NPCG2Recs`; `x_k..`: and from those of the other records of this file named there.

## Use

    bash make.sh NPCG2ChildH.N3C12_s99o512_r1_022.s99o512_r1_g02130 OUT

writes OUT/NPCG2ChildH/N3C12_s99o512_r1_022/s99o512_r1_g02130.lean. For many files: `bash make.sh list:FILE OUT` with one name a line. A tube takes about a third of a second on a free processor, a file has 214 tubes in 57 records on the average. It needs a C compiler, a processor with AVX2, and Python 3 with numpy, mpmath and python-flint. CC=... and PYTHON=... name others than gcc and python3.

## What is in the folder

- program/start_values.py: all solutions in the middle of a box, with 200 digits, from one polynomial in seven variables (data/polynomial.txt.xz) and a norm of degree 120
- program/newton.c: Newton steps for many points at once, plain double operations in a fixed order
- program/exact.py and exact.c: the test for a tube in whole numbers, all polynomials cut at degree 6
- program/records.py: the equations, centres and inverses (discrete Fourier transform over 16 x 16 x 16 points)
- program/children.py: parts of a box, start values carried along a straight line
- program/sharp.py and sharp.c: the records of this folder: another pair of equations for the root, start values carried in 384 steps, the test with terms up to degree 10, the reciprocals `sdl`
- program/texts.py: the main program
- data/frames/<list>.txt.xz: for each file one line `=== name, start, root, digits` and its text with the places where the numbers go. start = where the start values were found (`own` = in the middle of the box, `list` = in the middle of the first box of its list, then carried along); root = number of the root; digits = the first 16 digits of its SHA-256
- data/lists.tsv: for each list of boxes the first one, sc A0 A1 Tau0 Tau1
- samples/: two texts as make.sh writes them

The places are `@rl2` for the numbers of the root, `@c3` or `@c1` for those of a tube, one for each solution in the line `classes [..]` below, and `@sdl`. The digit says how the bound of the residual was taken: 2 = the sum over j of a bound of Y_ij times a bound of F_j; 3 = the same, but if the inverse of degree 2 fails and one of degree 6 is tried, the bound found with the first one is kept; 1 = a bound of the sum over j of Y_ij F_j. All of them pass the test in Lean; only the radii differ.

The program needs nothing from outside this folder (INPUTS.tsv: none). It says itself whether a text equals the published one; if one is different, make.sh ends with code 3.

## Versions and what repeats

The texts come out byte for byte with Python 3.13.5, numpy 2.5.5, mpmath 1.3.0 and python-flint 0.9.0. The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that.

Tested on December 27, 2026, by a second hand: make.sh of this folder wrote all 3,453 files in a plain Debian 13 (Python 3.13.5, numpy 2.5.3, gcc 14.2) on AMD processors, and every one has the published SHA-256; one file of each of the 120 forms of text was written on an Intel processor too, 120 of 120 the same. With one wrong mark in a frame make.sh ends with code 3.

## What Lean reads while it compiles such a file

Only the imported modules: N3SHARP.OwnHV1, N3BRegionLemV1, one of N3SHARP.FastV1, N3SHARP.ClassLV1, N3SHARP.ClassLV2 and N3SHARP.KillSplitV1, and the record in NPCG2Recs with the same name. No data file.
