# Cells with one zero: the light halves

The program and the tables of the 150,677 files `BA2RL.<list>L<number>` of input 33, and five short files on two of the charts as they are (`data/charts/`). For 40 of the 150,677 the start value of a cell is lost; they stand in `data/texts/` as texts, and `make.sh` copies them. All of them stand below the theorem `D3ASM1.LastThmR23`. The other half of the same cells, `BA2RC.<list>B<number>`, is in the folder `cells-one-zero-short-halves-as-texts`. `names/BA2RL.txt.zst` lists the 150,637 files that the program computes, `names/stored.txt.zst` the 40 stored texts; `NAMES_AND_SHA256.tsv.zst` gives the SHA-256 of each text. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh BA2RL.EFSNL0000 OUT        one file of up to ten cells
    bash make.sh --list EFSN OUT 0 8        all files of one list, here the first of eight parts
    bash make_many.sh NAMES OUT 16          all files named in the file NAMES (one a line), with 16 processes

## What a file says

A chart is a system of polynomial equations with three real parameters: 12 equations in 12 unknowns near a surface (`program/chart_near.py`, in Lean `BA2RL.CseE3P`), 11 in 11 away from it (`program/chart_far.py`, `BA2RL.CseE3F`). A cell is a small box of the parameters together with one solution of the equations over it. A light file holds the certificates of up to ten cells as integers. For each cell:

* `ts6` and `tsY` are the monomials, `pcs` the box (middle and half widths over 2^64),
* `cenSt` holds the centres of the solution as polynomials of degree 6 (in some cells 8) in the parameters, `ySt` an approximate inverse of the linear part with entries of degree 3; the coefficients, over 2^64, are packed into long numbers, 96 bits each,
* `radN` and `rinN` are radii over 2^64: for the real and the imaginary part of each unknown,
* the theorem `ok : rowRinF .. = true` is one test in integer arithmetic for the whole box, a parametric Krawczyk test, which the kernel evaluates (`decide +kernel`). What follows from it for the solutions is said and proved in the other half.

The five short files: `BA2RL.ChE3W` and `BA2RL.ChWHH` hold the equations of two further charts as lists of additions and multiplications, `BA2RL.CseWHH` the second of them with common parts joined, `BA2RL.CseE3W_ok` and `BA2RL.CseWHH_ok` prove that the joined list belongs to the chart.

## What the program does

`cells.py` reads the lines of the file from `data/cells/<list>.<k>.xz`: for each cell its number, the orders of the certificate, middle and half widths of the box (integers over 2^64) and an approximate solution in the middle, the start value. (A line `file 12 a p E3F` begins a file: number, kind of the last digits, way, chart; way `s` is explained below, `w` stands for a second rule for the radii. A line of a cell: number; degrees of the centres and of the inverse, degrees kept in the two parts of the test, bits a coefficient; middle; half widths; real and imaginary part of each unknown; for way `s` the signs named below.) Then `kernel.py`

1. improves the start value by Newton's method and follows the solution to 729 (or 1,331) nodes of the box,
2. fits the centres and the inverses at the nodes by polynomials and rounds the coefficients to integers,
3. looks for radii with which the test passes; the test is done in whole numbers (`rowtest.c`), the same numbers as in Lean.

`light.py` writes the text. In some lists with a very large third mass the solution is followed in other unknowns, in which neighbouring solutions are far apart (`scaled_nodes.py`, `chart_scaled.py`; way `s` in the tables).

## Where the tables come from

The boxes and the start values were found by searches that covered regions of the parameter space; the searches are not part of this folder. Tiny cells (half widths 2^-44) stand on the common face of two cells and join them; their start value is the centre polynomial of a neighbour at that point. Nothing about this enters the proof: Lean checks every certificate.

## What decides the last digits

* The start value counts with all its 17 digits.
* A matrix library adds long sums in pieces whose length follows the processor's cache, and solves small systems by steps that follow the processor. So our files are of three kinds: a = AMD with AVX-512, b = Intel with AVX-512, c = processors without AVX-512; the tables name the kind of every file. `numbers.c` takes these steps one by one, as the library (OpenBLAS, notice in the head of the file) took them for each kind, and `data/fit.xz` holds the constant matrices of the fit. So one processor writes all three kinds, and neither the processor nor the library behind numpy matters.
* For the third powers in `scaled_nodes.py` the tables say by a sign where the library's value was one unit of the last place away from the rounded one.

## Versions and time

Python 3.10 or later with numpy, a C compiler (gcc or clang), an x86-64 processor with AVX2 and fused multiply-add (made since about 2013). One to two seconds a file, and three more when the two C programs are compiled; all files together took some 53 processor hours. Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. While it compiles, a file reads no data and starts no program.

## What was tested

* Every one of the 150,637 files with a line in `data/cells/` was written by the program of this folder as it stands, on processors of AMD with AVX-512, and had the SHA-256 of `NAMES_AND_SHA256.tsv.zst`. The 40 texts and the five short files have it too.
* On an Intel processor: 1,008 files, all the same. With AVX-512 switched off and the library set to the steps of an older processor: 1,007 files, all the same.
* `make.sh` on a plain Debian 13 (Python 3.13.5, numpy 2.5.3, g++ 14.2): 68 files, all the same. `make_many.sh`: 3,045 files, the 45 copied ones among them, all the same; it calls the same functions. The rest was done with Python 3.14.4 and numpy 2.5.3; the three samples also with numpy 2.5.4.
