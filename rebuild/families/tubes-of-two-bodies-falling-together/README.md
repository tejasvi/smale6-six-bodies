# Tubes of two bodies that fall together: 4,621 files

One program writes the Lean files `TCP.<set>_<number>`, 36,906 tubes together.

## What such a file says

A file holds up to eight tubes. A tube is one solution of the equations of a chart for two bodies that fall together, over a box in three real parameters (u, C, t). Six unknowns are complex: a2, E, F, D12, D13, D23. Each tube is a namespace of its own, `PK2.<tube>`, with the box (`pcs`), six centres that are polynomials in the parameters (`cenSt`, degree 6 or 8), an approximate inverse of the linear part with entries of degree at most 3 (`ySt`), radii (`radN`) and inner radii (`rinN`), all as whole numbers. The kernel evaluates one test in whole numbers for the whole box at once, a form of Newton's method with Taylor polynomials.

* `tube`: for every point of the box the equations have a solution whose real and imaginary parts lie within the radii of the centres, and only one.
* `loc`: every such solution lies within the inner radii.

There are three charts, one for each class of the equations (`PK2.ChartR0CollMix1V1`, `2V1`, `3V1`, library).

## Use

    bash make.sh TCP.c_1 OUT                                         one file, a second
    bash make.sh LIST OUT 64                                         all modules named in the file LIST, 64 processes
    python3 program/tube_texts.py --all OUT 64 --sums SUMS           nothing is kept, every text is held against SUMS (module TAB SHA-256)

Needed: Python 3 with its standard library only, and a C compiler. No network. All files together take about one processor hour, less than 300 MB of memory a process.

## How a text is made

For every tube the table gives the chart, the box, the orders, two factors and ONE start value of the solution. The program follows the solution to the Chebyshev points of the box, fits the polynomials in double precision, rounds them to multiples of 2^-64 and finds first radii with the same whole-number test as the kernel. Then the radii are made as large as the test allows, by one relative size for all unknowns. For 24,151 later tubes the table gives the radii, and the program only adds the inner ones. 6 MB of tables stand in place of 3 GB of text.

The texts were first made with a matrix library whose last digits depend on the processor. `program/numbers.c` does every such step in one fixed order, and `data/fit.xz` holds the constant matrices of the fit. So the texts have the same bytes on every machine. Before the first text the program solves a few small systems and holds the results against a sum in `data/words.json`; if a compiler changes the order of the operations, it says so and stops with code 3. `numbers.c`, `row_test.c` and the functions around them come from the folder `bundles-of-certified-tubes`; here `numbers.c` also has the fused multiply-add and the absolute value in steps of its own.

## Data

* `data/tubes.xz`: one line a file: number of the bundle, kind of digits, and for each tube its name, chart, orders, factors, middle, half widths, start value (six complex numbers) and, where they are given, the radii.
* `data/sums.xz`: the SHA-256 sums of the published texts. The program holds every text that it writes against them; `NOT THE PUBLISHED TEXT` and code 1 tell of a damaged copy or of a compiler that changes last digits.
* `data/charts.json`: the equations of the three charts as straight-line programs. `data/fit.xz`: the constant matrices of the fit. `data/words.json`: the fixed head of the files.

## Same bytes

Every one of the 4,621 texts was made once with this program out of these tables and has the listed sum (AMD Zen 4, Python 3.13.5, glibc 2.41). 54 files, two of every set, were made besides, with the same bytes, on AMD Zen 5 with Python 3.14.4 and glibc 2.43, and there once more with a build for the oldest x86-64 processors, without the instruction for a fused multiply-add. For such processors the program works that operation out in exact steps of its own, because the software version in glibc 2.43 rounds some ties to the wrong side.

The head comments `/-! .. -/` of a file and of its parts name the first makers and programs. Lean stores them in the compiled file, so they stay as they are.

## Lean

Lean 4.35.0. Lean reads nothing but the imported files, all of them library.
