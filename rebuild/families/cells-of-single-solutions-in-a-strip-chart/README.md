# Cells of single solutions in a strip chart

One program writes 15,856 Lean files, 35 GB of text out of 18 MB: 11,793 files `EPJP.KG.EPJq<sheet>G<n>` with up to six cells each and 4,063 files `EPJP.KR.EPJq<sheet>C<n>` with one cell each; 69,445 cells in all.

## What a cell says

The masses of the three small bodies are e^12 r^2, e^12 and e^18 s^2, that of the large one is 1 minus their sum. The chart has the three real parameters (e, s, r) and thirteen complex unknowns with thirteen polynomial equations (`data/chart.json`). A cell is a box of the parameters. The text gives

* the approximate solution over the box: thirteen polynomials of degree 8 in the parameters (`cenSt`), all numbers whole multiples of 2^-64;
* an approximate inverse of the derivative: 13 x 13 polynomials of degree 3 (`ySt`);
* radii for the real and the imaginary part of every unknown (`radN`), and smaller ones (`rinN`).

Lean's kernel computes the test in whole numbers (`check_row_rin`). Then `tube` says: for every parameter of the box the equations have exactly one solution within the radii; and `loc`: it lies within the smaller ones. `leafQ` says that every solution in the cell has at least one of the four properties `TriHoldQ` (a bound on the energy), `T1P`, `QHQmixed` and `QA`, by which the files above rule it out. Its proof takes the unknowns as affine models over the whole box (most files), or as discs over the box or over parts of it (3,949 files `EPJP.KR`). In 1,408 of these, the sheets Z0600, Z0750 and Z1335, the cell itself stands in a file of its own, `PK2.EPJq<sheet>C<n>`, which the file imports; that file is not written here.

A sheet is one solution followed over a region of the parameters; the cells of a sheet fill this region. Other files of package `EPJP` join neighbouring cells and sheets, 109 more hold small boxes that bridge two cells (`EPJqb...`); they are texts in another folder. All stand below `D3ASM1.LastThmR23` (input 33).

## Use

    bash make.sh EPJP.KG.EPJqHZ1338G0000 OUT      one file, a second or two
    bash make.sh LIST OUT 64                       all modules named in the file LIST, 64 processes side by side

Needed: Python 3.9 or newer without any package, and a C compiler (`cc`, or `CC=...`). `PYTHON=...` chooses the interpreter. Nothing outside the folder is read.

## How the numbers come about

`data/cells/<sheet>.xz` has one line for each file: the form of the text, the kind of digits, and for every cell its box (as fractions) and the start value: the solution at the middle of the box, thirteen complex numbers with all their digits. From there everything is computed: Newton's method from the start value to 27 points and from these to the 11^3 Chebyshev nodes of the box, the fit of the polynomials, the inverses at the nodes and their fit, the rounding to whole numbers, and the radii, which come from the same test in whole numbers that the kernel repeats (`program/row_test.c`). `program/energy.py` finds the numbers of the energy bound for the older form, in exact fractions.

The start values were found by a search that followed each solution from box to box; for ten of the 54 sheets its records were lost; there the search was run again, and gave the same cells. The search is not part of this folder. The last digits of the texts depend on the last digit of the start value, so the table keeps them all.

## The same bytes on every machine

The texts were first made with a matrix library whose last digits depend on the processor. `program/numbers.c` does every such step in one fixed order, for each of the three kinds of processors that were used, and `data/fit.xz` holds the constant matrices of the fit. The table names the kind of each file (a: 11,668, b: 2,269, c: 1,919). Before the first text the program solves a few small systems and holds the result against a stored sum, so a compiler that changes last digits is noticed.

Tried, always the same bytes: all files on AMD Zen 5; one file of each sheet in a bare Debian 13 (Python 3.13.5, gcc 14.2, C library 2.41), on AMD Zen 4 and on Intel Sapphire Rapids; and the same files once more with a build for the oldest 64 bit processors, without the instruction for a fused multiply-add.

## Same bytes

Every one of the 15,856 files was written once by this folder, twelve files a call of `make.sh`, and has the listed SHA-256; all of them together took 2.3 processor hours. The program holds every text that it writes against `data/sums.xz`, says `NOT THE PUBLISHED TEXT` and ends with code 1 when the sum is another one (tried with one start value changed in its last digit).

The comments of a text name its first makers and their programs. Lean stores them in the compiled file, so they stay as they are.

## Lean

Lean 4.35.0, options `--threads=1 -DElab.async=false --tstack=1048576`. Lean reads nothing but the imported files.
