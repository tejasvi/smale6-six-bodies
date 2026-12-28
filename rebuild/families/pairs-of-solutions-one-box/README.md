# Pairs of solutions that may meet, one box at a time

Package `N3BW`: 1,382,779 Lean files. 80,474 boxes with 17 files each, some with 20, and six files that all boxes share. This folder writes 1,379,820 of them; 2,959 are given as texts (`texts.list`, `texts/`).

## What the files of one box say

The equations have three real parameters `e`, `s`, `v`. In some places two solutions come close to each other or meet, and then neither can be followed alone. Here both are enclosed at once: the two solutions are written as `c + eta * d` with `eta^2 = D`, and `c`, `d`, `D` depend smoothly on the parameters, also where `D` passes through zero.

For one box of parameters the files hold

* `W<box>`: the certificate. Centres (polynomials of degree 6 or 8 in the parameters), an approximate inverse of the linear part and radii, all as integers.
* `..K`, `..RS`, `..RA`, `..RB0` to `..RB2`, `..R`, `..T`: one interval Newton test for the whole box, in whole numbers, cut into parts that the kernel can evaluate. `..T` is the result: at every parameter point of the box the pair equations have a solution in the tube.
* `..PT`: the tube as one object, a tube of the pair equations of the chart.
* `WNORM<box>`, `WNORMQ<box>`, `..POS`, `..POSQ`: expressions in the unknowns of the pair, with multipliers, and the proof that their real parts are positive on the whole tube.
* `..BM`, `..BQ`: what follows at both solutions `c + eta * d`. Depending on the box, certain expressions are not zero there, or the product of one expression and the conjugate of another has negative real part. The files above this package conclude from it that neither solution counts.
* `..IQ`: the box itself, with rational corners, lies in the parameter set of the tube.
* Where a coordinate can vanish, or where the signs of two products are needed, there are three more files (`WNORMC`, `..POSC`, `..BC`, or `WNORMM`, `..POSM`, `..BN`).

## How to use it

    bash make.sh N3BW.WcP288Oa04Oa07whhuhBM OUT

writes that file and the others of its box below `OUT`. 5 to 60 seconds on one processor, by the kind of the exclusion. Needed: a processor with AVX-512 (see below), bash, zstd, a C compiler, Python 3 with numpy. Tried with Python 3.14.4 and numpy 2.5.3. Lean reads nothing while it compiles these files.

## Data

`data/boxes.tsv.zst`, one line a box: name, the unknown by which `d` is normalised, degrees, the six bounds, approximate values of the solution at the centre, the number of the arithmetic, the way of the exclusion. The approximate values were found by following the solutions from box to box in floating point. The program improves them by Newton's method, so they matter only up to the solution that they belong to.

The way of the exclusion says which expressions are tested and which multipliers make their real parts positive:

| way | boxes | multipliers and expressions |
|---|---|---|
| C | 9,159 | one constant for each expression |
| K | 64,462 | a polynomial in the parameters (degree 2 or 3) for each expression |
| Kc | 247 | the same, small coefficients rounded (degree 2 to 4) |
| S | 1,463 | the sign of one quotient, polynomials as multipliers |
| X | 314 | a coordinate can vanish: the expressions divided by it |
| Y | 286 | the same for the other coordinate |
| Ep, Em | 222 | the signs of two products, polynomials as multipliers; `p` or `m`: which sign |
| F1, Fa to Fd | 140 | the sign of one quotient, with a multiplier that follows the two solutions; the last letter: the room of the bounds (program/follow_rows_v2.py) |
| Da to Dd | 69 | the same for another quotient |
| Epa to Epd, Ema to Emd | 3,960 | the signs of two products, with multipliers that follow the two solutions; `Epdc`: the first test with the bounds `d`, the second with `c` |

## Which bytes come out

The certificate starts in floating point and is then rounded to integers. The matrix library inside of numpy (OpenBLAS) chooses its kernel by the processor and its block sizes by the size of the second cache, and the last digits follow from both. The files were made on several kinds of processors. `make.sh` therefore sets three variables of the environment, by the number in the table:

| number | OPENBLAS_CORETYPE | OPENBLAS_L2_SIZE | AVX-512 in numpy | boxes |
|---|---|---|---|---|
| 1 | SkylakeX | 1024 | yes | 28,664 |
| 2 | SkylakeX | 2048 | yes | 31,813 |
| 3 | Haswell | 512 | yes | 14,753 |
| 4 | Haswell | 512 | no | 5,092 |

How this was tested: every one of the 1,379,820 files that this folder writes was written by its programs and compared with the list of the Lean sources, and every one is the same byte for byte (the 80,323 files with a neutral head: the same as their table).

Neutral head: the files `..IQ` and the shared file `N3BW.NzW0V1` have a shorter first comment than the files that were compiled; the code is the same. `data/neutral_head_sums.tsv.zst` gives the SHA-256 of these texts as this folder writes them.

The processor: this was tried on AMD processors with AVX-512. On an Intel processor the boxes with number 1 come out with other last digits, and without AVX-512 the library stops with `Illegal instruction` at the boxes with the numbers 1 and 2. With `SAME_BYTES=0` the machine makes its own choice. Then the names, the statements and the shape of the files are the same and some numbers differ from about the thirteenth digit on; all files of one box must then come from the same run. Lean accepts such files (3 of 3 tried), but the texts `CellUnion1.C.*` of another folder compare numbers with these files and fit only the published bytes; for them this folder needs a processor with AVX-512.

The C library: in the 4,169 boxes whose multipliers follow the two solutions (the ways `F.`, `D.` and those of three or four letters that begin with `E`) some last digits also depend on the C library's square root and absolute value of complex numbers. The files were made with version 2.43; with version 2.41 a few of these boxes come out with other last digits in three files (`WNORM..`, `..BM`, `..POS`).
