# Records near a root, in three charts of a corner

A program for 35,392 Lean files of the package `CornerLean1H1`, the ones whose names begin with `CornerLean1H1.LZ`. As texts they are 41 GB, 4.6 GB packed; this folder has 0.4 MB.

    bash make.sh CornerLean1H1.LZT_0_1o64_1o16_1o4_0_1o32_R1RecV1 OUT
    bash make_many.sh NAMES OUT

`make.sh` reads nothing outside of this folder.

## What a leaf is

Close to a solution of the limiting equation (two of them, `R1` and `R2`) the equations split off an inner problem with 120 classes of solutions. Twelve of them run off when t tends to 0, and four (X near Y) have a chart of their own; both kinds stand in other folders. A leaf holds the other 104 over one box of three parameters. The name gives the chart and the box: `LZT_0_1o64_1o16_1o4_0_1o32_R1` is the chart `T`, the box [0, 1/64] x [1/16, 1/4] x [0, 1/32] (`o` = over, `m` = minus) and the first solution. The charts describe the corner where the second and third mass are nearly equal, with tau^3 the first mass and m* = (1 - tau^3) / 2:

* `T`: (tau, w, t), the second mass is m* + t^3 w;
* `Vpp`, `Vpm`: (tau, eta, s), the second mass is m* + eta^6 or m* - eta^6, and t = eta^2 s^2.

A leaf is 24 or 25 files. `RecV1` holds the numbers; `Ch0V1` .. `Ch12V1` and `Sep0V1` .. `Sep8V1` let the kernel evaluate the tests on them; `V1` and `ZV1` put the tests together. The end is `hZ : BoxTubesOKNBGZ ..`: for every point of the box each of the 104 tubes contains a zero of the equations; at a zero in the tube the exclusion test of its record holds (it says why such a solution belongs to no configuration of the bodies; for one or two corner tubes this comes from certificates of their own, and it needs 0 < t in the chart `T`, eta not 0 in the others); two tubes have no point in common; the solution u of the limiting equation is unique in its disc.

## How the program works

Only `RecV1` has digits, and they are searched anew:

* `follow.py` leads the solutions from one known point (`data/reference_PM.json`) to the centre of the box;
* `start_list.py` sorts them by their charts L, X and B;
* `leaf_record.py` takes each solution round a torus of 12 x 12 x 12 complex points about the box by Newton steps, gets polynomials of degree 8 by a Fourier transform (52 bits), the inverse of the linear part as polynomials of degree 4 (32 bits), widens the radii until the same test in whole numbers passes that Lean makes, and looks for the first exclusion test and the first key that hold;
* `make.py` writes the texts.

`data/kind_*.json` holds the equations of the three charts as straight-line programs. `data/leaves.tsv` holds for each leaf the radius of u, the radii of the corner tubes (they were widened to contain the discs of the corner certificates), and the first 16 digits of the SHA-256 of our file.

## The last digits

The centres have 52 bits, so the last digit hangs on the code that the matrix library chooses for the processor. All our 1,442 files were made with the kernel SkylakeX of OpenBLAS; `make.py` chooses it by itself, which needs a processor with AVX-512, and compares the sum. On another processor the file is written all the same, with other last digits, and `make.sh` says so and ends with code 3. Lean accepts such a record all the same (1 of 1 tried, written on an AMD processor without AVX-512), and the five published files that import it and were tried hold over it (four of the same leaf, one of `T2H1.PMWC`).

All 35,392 files were written by this folder and their sums compared with those of the published texts: none is different, none is missing.

Used: Python 3.14.4, numpy 2.5.3 (with its own OpenBLAS), python-flint 0.9.0, Linux, AMD processors of two generations with AVX-512. Under Python 3.13 with the C library 2.41 three record files drawn by lot came out the same. A record file (26 MB) takes 5 to 15 minutes of one processor, and `PROCESSES=4` shares the work; all other files need no time at all. `samples/` holds two of the small files; for a record `make.sh` itself says whether its sum is the published one.

## Compiling

Lean reads only the imported modules. Our files were compiled with `-j1 -DElab.async=false`.

The head comment of a text names the program that wrote it and the file name of its record, as it did; so the sums are right.
