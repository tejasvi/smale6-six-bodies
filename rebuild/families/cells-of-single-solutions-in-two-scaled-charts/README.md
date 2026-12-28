# Cells of single solutions in two scaled charts: 3,573 files

One program writes the Lean files `PBSS.*` (2,160 files) and `PBST1.*` (1,413 files), 52,062 cells together.

## What such a file says

The masses are 1, m1, m2, m3, none below 1. Ten polynomial equations (`NKTube.DC10.Z10`, a file of the library) have ten complex unknowns: d0, d1, d2, d3, one for each of the four masses, and R01, R02, R03, R12, R13, R23, one for each pair. A chart replaces the three masses by three parameters and the ten unknowns by scaled ones, so that boxes reach far into the region where the masses grow without bound:

* chart T1 (`PBST1`): parameters 1/m1, q = (m2/m3)^(1/3), V = (m1/m3)^(1/6) (m3/m2)^(2/9), box by box for eight solutions;
* chart T1S (`PBSS`): the first parameter is e, defined by sqrt(m1) = 1 + sqrt(m1/m3) (1 + e). So e = 0 is the surface 1/sqrt(m1) + 1/sqrt(m3) = 1, and the boxes go up to it and across it. The other two parameters are q and V, the unknowns have constant scales, and m1 <= m2 <= m3 is asked.

A file has up to 20 cells `C<number>`. A cell is a box of the three parameters with a tube around one solution. Its theorem `held` speaks of the closed set M of all masses whose parameters lie in the box:

* for every mass in M the tube holds exactly one solution of the ten equations (`Piece`);
* the tube is closed, every point near one of its solutions, with its mass in M, lies in the tube too, and over every mass it holds finitely many solutions (`TubeFacts`);
* at every solution in the tube three inequalities hold (`TriHoldQ`): the real parts of E, wE and w^2 E are at most S, where w is a primitive third root of unity, E the sum of m_a m_b (1 + d_a d_b) R_ab over the six pairs and S the sum of m_a m_b.

Lean's kernel proves it by tests in whole numbers: an interval form of Newton's method with Taylor polynomials (`light`, `light_ok`), and the signs of three expressions over the box (the last test in `held`).

## Use

    bash make.sh PBSS.Z1316S.D102.M9 OUT                             one file, some three seconds
    bash make.sh LIST OUT 64                                         all modules named in the file LIST, 64 processes
    python3 program/cell_texts.py --all OUT 64 --sums SUMS           nothing is kept, every text is held against SUMS (module TAB SHA-256)

Needed: Python 3 with its standard library only, and a C compiler. No network. All files together take about two processor hours, less than 300 MB of memory a process.

## How a text is made

For every cell the table gives the box and ONE start value of the solution. The program follows the solution to 11 x 11 x 11 points of the box, fits polynomials of degree 8 to it and of degree 3 to the inverse of the derivative, rounds them to multiples of 2^-64, finds the radii with the same whole-number test as the kernel, and writes the text. 11 MB of tables stand in place of 12 GB of text.

The texts were first made with a matrix library whose last digits depend on the processor. `program/numbers.c` does every such step in one fixed order, and `data/fit.xz` holds the constant matrices of the fit. So the texts have the same bytes on every machine. Before the first text the program solves a few small systems and holds the results against a sum in `data/words.json`; if a compiler changes the order of the operations, it says so and stops with code 3. `numbers.c`, `row_test.c` and the functions around them come from the folder `bundles-of-certified-tubes`; here `numbers.c` also has the fused multiply-add and the absolute value in steps of its own.

## Data

* `data/cells.xz`: one line a module: chart, box, and for each cell its number, middle, half widths and start value (ten complex numbers).
* `data/sums.xz`: the SHA-256 sums of the published texts. The program holds every text that it writes against them; `NOT THE PUBLISHED TEXT` and code 1 tell of a damaged copy or of a compiler that changes last digits.
* `data/charts.json`: the equations of the two charts as straight-line programs.
* `data/words.json`: the fixed parts of the texts. T1 and T1b are the same chart with two forms of the last test.
* `data/fit.xz`: the constant matrices of the fit.

## Same bytes

Every one of the 3,573 texts was made once with this program out of these tables and has the listed sum (AMD Zen 4, Python 3.13.5, glibc 2.41). 17 files of both families were made besides, with the same bytes, on an Intel processor (Sapphire Rapids), on AMD Zen 5 with Python 3.14.4 and glibc 2.43, and there once more with a build for the oldest x86-64 processors, without the instruction for a fused multiply-add. For such processors the program works that operation out in exact steps of its own, because the software version in glibc 2.43 rounds some ties to the wrong side.

The head comment `/-! .. -/` of a file names its first maker and program. Lean stores it in the compiled file, so it stays as it is.

## Lean

Lean 4.35.0 with the options `--threads=1 -DElab.async=false --tstack=1048576`. Lean reads nothing but the imported files; the charts and the kit of the test (`PBT1.*`, `PBTS.*`, `LBL4H3.*`, `PKL.*`) stand in other folders.
