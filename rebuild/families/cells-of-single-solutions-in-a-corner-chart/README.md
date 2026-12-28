# Cells of single solutions in a corner chart

One program writes 10,175 Lean files `B1NF.B.KL6..`, 2.9 GB of text out of 4.4 MB.

## What such a file says

The chart has the three real parameters p, be and om with p^2 = m_a / m_c, om^4 = m_b / M and (om be)^6 = m_c / M, where a, b and c are three of the bodies and M is the sum of all masses. It has twelve complex unknowns with twelve polynomial equations (`data/chart.json`), which are regular at p = 0 and at be = 0. A file holds one cell, a box of the parameters:

* the approximate solution over the box: twelve polynomials of degree 8 in the parameters (`cenSt`), all numbers whole multiples of 2^-64;
* an approximate inverse of the derivative: 12 x 12 polynomials of degree 3 (`ySt`);
* radii for the real and the imaginary part of every unknown (`radN`), and smaller ones (`rinN`).

Lean's kernel computes the test in whole numbers (`check_row_rin`). Then `tube` says: for every parameter of the box the equations have exactly one solution within the radii; and `loc`: it lies within the smaller ones. What follows for the problem is shown by the files `B1NF.K`, `B1NF.K2` and `B1NF.L` of the same box; they are texts in another folder. All stand below `D3ASM1.LastThmR23` (input 33).

In a name, the three digits and the signs (`ppp` for + + +, `pmp` for + - +) name the solution, `C`, `G` or `H` with a number the box, and every `S` with three digits a cut into parts.

## Use

    bash make.sh B1NF.B.KL6f000pppC0000S010 OUT      one file, less than a second
    bash make.sh LIST OUT 64                          all modules named in the file LIST, 64 processes side by side

Needed: Python 3.9 or newer without any package, and a C compiler (`cc`, or `CC=...`). `PYTHON=...` chooses the interpreter. Nothing outside the folder is read.

## How the numbers come about

`data/cells.xz` has one line for each file: its box (as fractions) and the start value, the solution at the middle of the box, twelve complex numbers with all their digits. From there everything is computed: Newton's method from the start value to 27 points and from these to the 11^3 Chebyshev nodes of the box, the fit of the polynomials, the inverses at the nodes and their fit, the rounding to whole numbers, and the radii, which come from the same test in whole numbers that the kernel repeats (`program/row_test.c`).

The start values are the solutions of larger cells of an earlier tree, followed in small steps to the middle of each box. This was done again for the table, with the first program and the first trees. In four of five trials a text changes with the last digit of a single start number, so the table keeps them all.

## The same bytes on every machine

The texts were first made with a matrix library whose last digits depend on the processor. `program/numbers.c` does every such step in one fixed order, that of the first processors (Intel with AVX-512), and `data/fit.xz` holds the constant matrices of the fit. Before the first text the program solves a few small systems and holds the result against a stored sum, so a compiler that changes last digits is noticed.

Tried, always the same bytes: all files on AMD Zen 4; 43 files, by lot and of every kind of name, in a bare Debian 13 (Python 3.13.5, gcc 14.2, C library 2.41), on AMD Zen 4 and on Intel Sapphire Rapids; and the same 43 once more with a build for the oldest 64 bit processors, without the instruction for a fused multiply-add.

## Same bytes

Every one of the 10,175 files was written once by this folder, fifteen files a call of `make.sh`, and has the listed SHA-256; all of them together took a third of a processor hour. The program holds every text that it writes against `data/sums.xz`, says `NOT THE PUBLISHED TEXT` and ends with code 1 when the sum is another one (tried with one changed half width of a box).

The first comment of a text names its first maker and program. Lean stores it in the compiled file, so it stays as it is.

## Lean

Lean 4.35.0, options `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files.
