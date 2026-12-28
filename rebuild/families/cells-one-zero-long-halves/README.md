# Cells with one zero: the long halves

The program and the tables of 86,766 Lean files of input 33. They stand below the theorem `D3ASM1.LastThmR23`. `MAP.tsv` counts them by family; `names/` lists them. Each file holds the certificates of up to ten cells, 863,960 cells in all. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh B40SL.F23CH1SL0000 OUT        one file
    bash make.sh --run B40SL.F23CH1S OUT       all files of one run

## What a file says

A chart is a system of 11 polynomial equations in 11 unknowns with three real parameters (`program/rows/rows_e3f_v1.py`; its head says what the unknowns are). A cell is a small box of the parameters together with one solution of the equations over it. For each cell the file holds, as integers, the box (`pcs`), centres of the solution as polynomials of degree 6 in the parameters (`cenSt`), an approximate inverse of the linear part with entries of degree 3 (`ySt`) and radii (`radN`, `rinN`). Its theorem `ok : rowRinF .. = true` is one test in integer arithmetic for the whole box, a parametric Krawczyk test, evaluated by the kernel (`decide +kernel`).

The other half of the same ten cells imports this file and turns the test into statements about the solutions: for `B40SL.<run>L0012` it is `B40SC.<run>B0012`; the comment at the head names it. These short halves stand as texts in other folders of this release.

645,621 cells are straight, given by a middle and three half widths. 218,339 are slanted: all points p0 + A t with t in the cube [-1, 1]^3 and a 3 x 3 matrix A. These are thin cells along a fold, where two solutions come close to each other.

## What the program does

One line of `data/<family>/<run>.xz` is one file; for each cell it holds the orders of the certificate, the box and a start value of the solution. `program/light.py` then

1. takes some Newton steps at the middle of the box. Where the table says `true` behind the start value, that value is already the result of these steps. For 10,099 cells the start value belongs to other parameters, which the table names; the solution is followed from there to the middle first,
2. follows the solution to a set of nodes of the box, fits the centres and the inverse by polynomials and rounds them to integers,
3. looks for radii with which the exact integer test passes (`program/kit/pk2k_v1.c`, whole numbers only), and writes the text.

`data/runs.tsv` lists the 675 runs with their numbers of files and cells.

## Where the tables come from

The boxes and the start values were found by searches that covered regions of the parameter space. The searches are not part of this folder. Nothing about them enters the proof: Lean checks every certificate.

## Versions and time

Python 3.14.4 with numpy 2.5.3, a C compiler, a processor with AVX-512. Three to six seconds for a file of ten cells. Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. While it compiles, a file reads no data and starts no program.

## What decides the last digits

* The start value counts with all its 17 digits. A start value of the same solution with other last digits gives a certificate with other last digits.
* The matrix library adds long sums in pieces whose length follows the processor's cache, so our files are of three kinds: a = AMD with AVX-512 (256 terms), b = Intel (128), c = processors without AVX-512 (192). `kit/digits.py` takes these products in pieces of fixed length, and the fixed matrices of the fit stand in `data/fit_a.xz`, `fit_b.xz` and `fit_c.xz`. So one machine writes all three kinds: 50,805 files of kind a, 20,882 of kind b, 15,079 of kind c.
* On a processor without AVX-512 the kinds a and b come out with other last digits; `make.sh` then says so and ends with code 3. Lean accepts such long halves themselves (9 of 9 tried). But the short halves, texts of `cells-one-zero-short-halves-as-texts` and `cells-of-one-slab-as-texts`, compare numbers with the long halves and fit only their published bytes (tried over other digits: 8 of 8 failed). For them this folder needs a processor with AVX-512.

## What is not here

The long halves of the same families whose start values we no longer have. They stand as texts in the folder `cells-one-zero-long-halves-as-texts`.

## What was tested

Every file named in `names/` was written by this program from the numbers in `data/`, and every text had the SHA-256 of our list: 86,766 of 86,766.

The size of the processor's second cache does not matter: our processors have 1,024 KB, and 200 files by lot came out the same with 256, 512, 1,280 and 2,048 KB.
