# Leaves in the corner charts

A region of the three parameters (tau, m2, t) of the leading problem is covered near the corner m2 = 0, t = 0 in charts of its own: tau = kappa^2 mu^8, m2 = mu^12, and t = theta mu^6 (charts M and M4), t = phi^2 mu^6 (charts S4), or t = a^6 with mu = a b (charts T). In each chart the region is cut into boxes. For every box and each of the two near roots of the first unknown there is one leaf. It lists 120 tubes and shows four things: each tube holds exactly one zero of the chart's equations for every parameter point of the box; no two tubes meet; there is a condition of the leading problem that the zero in the tube fails; and since there are no more than 120 zeros, no point of the leading problem lies over the box near this root. There are 5,364 leaves in 312,680 files (`NPGC1L...`).

    bash make.sh NPGC1L.LfEM4MMQR_f0_0_0_0_r2V1 OUT

writes one file. `bash make_many.sh NAMES OUT` writes all modules named in the file NAMES, one a line. `python3 program/make.py <leaf> OUT all` writes all files of one leaf. The program reads nothing outside this folder.

## Kinds of files

* `<leaf>RecV1` (5,364 files, 10 to 34 MB each): the record of the leaf, all numbers as integers.
* `<leaf>Ch<c>V1` (237,584): the tube test `chunkBC` (or one of two faster forms, `chunkBU` and `chunkBV`) says yes for a block of tubes, decided by the kernel.
* `<leaf>Sep<g>V1` (64,368): the separation test `sepRB` says yes for a group of rows of the pair table, decided by the kernel.
  Both kinds hold only names and row numbers.
* `<leaf>V1` (5,364): all blocks put together, with the theorems' data `reg` (the family of the 120 zeros) and `piece` (no point of the leading problem over this box near this root).

## Where the texts come from

`data/leaves.tsv` has one line a leaf, in twelve columns: name, chart, tubes a block, form of the test in each block (one letter if all are alike), form of the last file, number of the root and name of the record as they stand in the heads, edition of the record's head, lower and upper corner of the box, kernel of the matrix library, near root. The small files are written from this line alone, with nothing but Python's own library, in less than a second.

A record is computed anew. `data/starts.tsv.zst` holds one line a leaf: its name, the first unknown at the centre of the box, and the 120 solutions there, each with its kind, its number and the values of its unknowns (real and imaginary parts, decimal numbers that give the double precision numbers of the first computation exactly). `data/charts/` holds the equations of the charts as straight line programs. `program/generator/` follows each solution over a torus around the box and takes the centre polynomials (degree 8) and the inverse derivative (degree 4) from a discrete Fourier transform. From there on it works in exact integer arithmetic: it looks for the radii until the tube test holds, for a number that shows which condition the zero fails, and for a separating key for each of the 7,140 pairs.

Two C files do nearly all of the computing. For a record `make.py` compiles them into a temporary folder that is gone at the end. `program/generator/linear.c` solves the small linear systems and follows the solutions in double precision; `program/generator/exact.c` multiplies the polynomials with whole numbers as coefficients.

The start points can be found again as well. They are the roots of the chart's equations at the centre of the box, rounded to double precision. For 512 boxes they were not kept from the first computation and were computed a second time, with 200 binary places. Rounded values are not enough: in a test with start points rounded to six decimals, 8 of 18 tubes had other last digits, and one such tube gives the record another checksum.

## The same bytes

The numbers come from floating point, so their last digits depend on the order of the operations. The first computation used the matrix library inside numpy, which has one order for processors with AVX-512 and another for processors with AVX2. `linear.c` holds both, step by step. Column 11 of `data/leaves.tsv` says which one a record was made with (S or H), and `make.py` sets it. So the processor no longer matters, as long as it is an x86-64 one with AVX2 and fused multiply-add (made since about 2013).

You need Python 3 with numpy, a C compiler (`cc`, `gcc` or `clang`, or the one named in `CC`), and for the records the program `zstd` (in Debian the package of that name), which unpacks `data/starts.tsv.zst`; Python 3.14 and later read that file alone, with their module `compression.zstd`, where it is built in. Where both are missing, a record stops, and the message may say no more than `no start points for <leaf>`. The texts of the list come out in a plain Debian 13 (Python 3.13.5, C library 2.41, numpy 2.5.3, gcc 14.2) and in Ubuntu 26.04 (Python 3.14.4, C library 2.43, gcc 15.2, numpy 2.3.5, 2.4.1, 2.5.3 and 2.5.4).

Without a C compiler the program still works, with numpy's own matrix library and Python's long integers. Then it has to be numpy 2.5.3 from the Python Package Index, and the records with an S need a processor with AVX-512. A record then takes 10 to 40 processor minutes with python-flint, and longer without it.

Tests, on processors of AMD (Zen 3, Zen 4, Zen 5) and Intel (Sapphire Rapids): All 312,680 files were written again with this folder in a plain Debian 13, and every one has the checksum of the list. On Intel, 7 records were written as well, with the same result. On a processor without AVX-512 (AMD, Zen 3), 17 records were written, one of every chart with each of its orders, with the same result.

Two short records for a first test of your machine:

    NPGC1L.LfEM4MMQR_f0_0_0_0_r2RecV1   kernel H   9,743,576 bytes   bb26626571bc8702db1e68f369d1f51bfcdfd38025df11c01a748b74eb95587f
    NPGC1L.LfES4MMA_r0_0_4_r1RecV1      kernel S   9,573,095 bytes   7faf6ecadf94559080a6d38c899fa5d609c9f7ee8287f1a3c7900024398f9e66

## Time

All small files together take half a minute with `make_many.sh`. A record takes one to three processor minutes, all 5,364 took 212 processor hours on busy machines. `LANES=<n>` sets the number of processes (default: all processors); `make_many.sh` computes that many records side by side, some 400 MB of memory each. If `python3` has no numpy, name another one: `PYTHON=/path/to/python bash make.sh ...`.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files were compiled with `--threads=1 -DElab.async=false --tstack=1048576`. A block of the tube test needs up to 20 GB of memory in its plain form.
