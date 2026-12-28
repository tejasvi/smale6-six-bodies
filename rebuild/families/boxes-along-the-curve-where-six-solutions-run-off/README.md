# Boxes along the curve where six solutions run off, in two corner charts

Near one of two roots of a limit equation the chart equations have 120 classes of solutions. The equations have three parameters mu, theta and w: the second mass is `mu^12`, the first `theta^3 mu^12`, the third is what is left to 1, and `t = w mu^6`. The boxes of this folder are strips on both sides of `w = 1`, where six of the classes run off in the ordinary unknowns. They get a chart of their own here with sixteen unknowns. The boxes lie in two corner charts: `PW` with `mu = p q^2`, `theta = p^4 q^4`, and `QW` with `mu = p q^2`, `theta = q^4`; the third coordinate is w in both.

Every file group treats one box: every class of solutions gets a polynomial of degree 8 in the three coordinates for each of its unknowns, an approximate inverse and radii, together a tube, and Lean's kernel computes in whole numbers the test of every tube (`tubeBC`, in groups: `chunkBC`) and the test that tubes of different classes are apart (`sepB`, in groups: `sepRB`). The last file of a group puts the answers together: `piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`, one chart piece of the cover.

8,208 Lean files with the prefix `NPBS3X`, 152 boxes with 54 files each (76 in the chart `PW`, 76 in `QW`):

* `..RecV1` (152): the numbers of the box: `RU` for the root itself, `RC0` to `RC119` for the classes, and which pairs of classes are kept apart by which key;
* `..Ch0V1` to `..Ch39V1` (6,080): the kernel's test of up to six classes, of one class each where the tests are long (Lean needs some 120 GB of memory for a class with sixteen unknowns);
* `..Sep0V1` to `..Sep11V1` (1,824): the kernel's test that tubes of different classes are apart;
* `..V1` (152): everything put together.

## How to write a file again

    bash make.sh NPBS3X.czPE_PW_48_0_896_wL04_sv21_r3g7_R2RecV1 OUT

writes the file and the other 53 of its box. FOR ANY OTHER FILE than `..RecV1` it takes a second: these 8,056 files are the same for every box but for the names, and the 53 files of the box are written without its numbers. The samples are three of them.

Nothing is stored but the boxes: `program/record.py` reads `data/records.tsv` (one line a box: chart, centre, half widths, digits). For a number file it calls

1. `seeds_lab_v1.py`: 96 of the 120 classes from their limits for mu to 0, followed to the centre of the box; `xeb_seeds_lab_v2.py` and `xseeds_lab_v3.py`: the classes that run off or cross each other, with sixty digits; `seeds_with_sixteen_unknowns.py`: the six that run off at `w = 1`, carried into their own chart;
2. `mm_band_gen_s3.py`: follows every solution around the box, takes the Taylor coefficients by a Fourier transform, inverts the derivative, finds radii that pass, and evaluates the same tests as the kernel, in whole numbers (`ptmc1_*.py`; the same numbers faster in `exact_checks.c`). `data/equations.json.xz` has the equations, tests and keys of the ten kinds of tubes in both charts;
3. `write_texts.py`: writes the texts.

## The last digits

The polynomials are found in floating point, and the files were made on processors with AVX-512, for which the library for linear algebra has kernels of its own. The letter `a` at the end of a line of the table stands for these digits; `linear.c` gives them on every x86-64 processor with AVX2, for the small linear systems and inverses and for the call that follows a solution over the box. One group is the exception: on a processor without AVX-512 most of the 38 number files `NPBS3X.czPE_PW_48_0_896_*_R2RecV1` come out with other last digits (4 of 5 tried; in the other three groups 14 of 14 had the published bytes). `make.sh` does not say so; `rebuild.py` compares the sum. Lean accepted the three such files that were tried, and the finished files directly above them hold unchanged (17 of 17). C libraries differ in the last digit of the length and the square root of a complex number: `same_digits.c` has them written out and is laid in front of the C library while the programs run (`LD_PRELOAD`). Where another library gives another last digit, the file is another one but as good: the kernel tests every number.

Versions: Python 3.14.4 on glibc 2.43, numpy 2.5.3, python-flint 0.9.0, sympy 1.14.0, mpmath 1.3.0, any C compiler for x86-64.

A number file takes some 20 minutes of one processor and 5 GB of memory for each process (`PROCESSES` says how many may run, 4 if nothing is said; with too little memory the program stops and says so). The files take 2.6 GB as plain text, nearly all of it the number files.

## What was compared

All 8,208 files (152 boxes) were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of a file names a program that wrote it and one maker. The heads are left as they are.
