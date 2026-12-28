# Boxes near a root, in charts that reach a corner

Near one root of a limit equation the chart equations have 120 classes of solutions, also where the first and the second mass tend to zero together. The equations have three parameters: `tau` (its cube is the first mass), `m2` (the second mass) and `t`; the third mass is `1 - tau^3 - m2`. The boxes of this folder lie in nine charts with three coordinates of their own, kappa, mu and a third one, with `tau = kappa^2 mu^8` and `m2 = mu^12`; `t` is given by all three (`t = r^2 mu^24` in the charts `Q8In` and `Q8Out`). In the charts with a `W` in their name mu itself is a product `rho sigma`. So a box may touch the faces on which a coordinate is zero, and the corner where such faces meet.

Every file group treats one box: every class of solutions gets a polynomial of degree 8 in the three coordinates for each of its unknowns, an approximate inverse and radii, together a tube, and Lean's kernel computes in whole numbers the test of every tube (`tubeBC`, in groups of ten: `chunkBC`) and the test that tubes of different classes are apart (`sepB`, in groups: `sepRB`). The last file of a group puts the answers together: `reg` (what the tests give for the whole box) and `piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`, one chart piece of the cover.

5,688 Lean files, 162 boxes with the prefix `TSW1L` and 154 with `TSH1L`, eighteen files each:

* `..RecV1` (316): the numbers of the box: `RU` for the root itself, `RC0` to `RC119` for the classes, and which pairs of classes are kept apart by which key;
* `..Ch0V1` to `..Ch11V1` (3,792): the kernel's test of ten classes each;
* `..Sep0V1` to `..Sep3V1` (1,264): the kernel's test that tubes of different classes are apart;
* `..V1` (316): everything put together.

## How to write a file again

    bash make.sh TSH1L.Q11BPc000RecV1 OUT

writes the file and the other seventeen of its box. Nothing is stored but the boxes: `program/record.py` reads `data/records.tsv` (one line a box: chart, centre, half widths, table of start values, name of the record in the heads, digits) and calls

1. `gen_chart.py`: the 120 solutions at one point of the chart (`data/start/*.json`) are followed to the centre of the box; every solution is followed around the box, its Taylor coefficients are taken by a Fourier transform, the derivative is inverted, radii are found that pass, and the same tests as the kernel's are evaluated in whole numbers (`ptmc1_*.py`; the same numbers faster in `exact_checks.c`). `gen_chart_q8.py` does it for `Q8In` and `Q8Out`; their start values come from a chain of points (`data/chain.tsv`) by way of the equations in `data/S`. The folders `data/Q..` have the equations, tests and keys of every kind of solutions in each chart;
2. `emit_tab_leaf_rf_v4.py`: writes the texts.

Ten boxes end at a third (chart `Q11A36`, names with `T0` and `T2o3`): their centre and half width were rounded down to 60 binary places when they were made, and the table gives these numbers.

## The last digits

The polynomials are found in floating point, and the files were made on processors with AVX-512, for which the library for linear algebra has kernels of its own. The letter `a` at the end of a line of the table stands for these digits; `linear.c` gives them on every x86-64 processor with AVX2, for the small linear systems and inverses and for the call that follows a solution over the box. C libraries differ in the last digit of the length and the square root of a complex number: `same_digits.c` has them written out and is laid in front of the C library while the programs run (`LD_PRELOAD`). Where another library gives another last digit, the file is another one but as good: the kernel tests every number.

Versions: Python 3.14.4 on glibc 2.43and Python 3.13.5 on glibc 2.41 (all files too, on another machine), numpy 2.5.3, python-flint 0.9.0, any C compiler for x86-64.

One processor, less than 1 GB of memory: two to three minutes for a box; `PROCESSES` says how many processes may run (4 if nothing is said). The files take 8 GB as plain text.

## What was compared

All 5,688 files (316 boxes) were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of a file names the program that wrote it and one maker. The heads are left as they are.
