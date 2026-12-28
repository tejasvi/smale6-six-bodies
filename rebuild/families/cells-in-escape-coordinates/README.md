# Cells in escape coordinates

Package `PEGC`, 30,668 Lean files. This folder writes 8,761 of them, the large ones (34.6 GB of text): the light modules `PEGC.L..` with cells of one zero. The other 21,907 files are given as texts (`texts.list`): the light modules with pairs of zeros (`PEGC.L..pmbn..`, 714 files), the modules `PEGC.T..`, `PEGC.Z..` and ten files of the two charts. The files stand below `D3ASM1.LastThmR23` (input 33).

## What such a file says

The equations are written in coordinates in which the zeros that run to infinity stay finite: eleven equations in eleven unknowns, with three real parameters. A cell is a box of parameters, or a slanted box. For up to 24 cells the file `PEGC.L<name>` holds whole numbers and nothing else that matters:

* `pcs`: the three parameters as linear functions over the cell, `cenSt`: the centre, a polynomial of degree 6 or 8 in the parameters for each unknown, `ySt`: an approximate inverse of the linear part, polynomials of degree 2 or 3, `radN`, `rinN`: radii.
* `theorem ok : PKL.Fast.certOKF .. = true`: the kernel computes an interval Newton test on these numbers and it answers yes.

The file `PEGC.T<name>` turns this into a statement about zeros (`PK2.RG.PTube1.OK`): at every parameter point of the cell the equations have exactly one zero in the tube, and it lies strictly inside. The tube at a point is a box around the centre, a rectangle for the real and the imaginary part of each unknown.

## How to use it

    bash make.sh PEGC.L3omn0254 OUT
    bash make.sh @names.txt OUT
    JOBS=16 bash make.sh ALL OUT

writes the text (the texts) below `OUT`. 5 to 10 seconds for one file on one processor; all 8,761 files take about 15 processor hours. Needed: bash, zstd, a C compiler, Python 3 with numpy. No setting and no particular version of numpy; an x86-64 processor with AVX2 and FMA (since about 2013) of any maker. Several calls may write into the same `OUT` side by side. Lean reads nothing while it compiles these files.

## Where the numbers come from

`data/leaves.tsv.zst` has one line a file: name, kind of the processor on which it was first made (next point), the first 16 digits of the SHA-256 of the text, and its cells. A cell is given by its name, the equations (`y`, `q`, `p`, `M0`, `M1`: `program/equations_*.py`), a letter of the search, centre and half widths of the parameters, the setting that passed the test (degree of the centre, degree of the inverse, two degrees of the test), and the zero at the centre from which it started. These start values came out of a search over boxes in floating point; they matter only up to the zero that they belong to. For 1,264 cells the smallest radii are given too: these cells join two others and need wide tubes.

From this the program follows the zero over the cell by Newton steps, takes the Taylor coefficients of the centre and of the inverse from the values at points with all three |u| = 1, rounds them to whole numbers over 2^64, and finds radii for which the exact test (`pk2k_v3.c`, whole numbers only) says yes.

## Which bytes come out

The certificate starts in floating point and is then rounded. The files were made with a matrix library on three kinds of processors, and its last digits depend on the kind: on the order in which a long sum is added, and on which products are rounded alone. `program/numbers.c` does every such step in the order of each kind (the products of matrices, the inverses, the linear systems in Newton's method and for the radii), and `data/fit.txt` holds the one constant matrix that the kinds computed differently. So the texts depend neither on the processor nor on a library.

| kind | instructions | long sums in pieces of | files |
|---|---|---|---|
| 1 | AVX-512 | 256 | 2,785 |
| 2 | AVX-512 | 128 | 3,262 |
| 3 | AVX2 | 192 | 2,714 |

All 8,761 files were made again with this folder and have the SHA-256 of the list of the Lean sources. Eight files of all kinds were also tried on a processor of another maker, without AVX-512, with Python 3.13.5 and 3.14.4, and with numpy 2.2.6 and 2.5.3: the same bytes each time.

The program holds every text against the first 16 digits of its sum. If one came out otherwise, for instance because a compiler fuses products that `numbers.c` keeps apart, the program says so and does not write it; with `SAME_BYTES=0` it writes it all the same: names, statements and shape of the file are the same, some numbers differ from about the thirteenth digit on.

## Code of others

No code of others stands in this folder. The order of the floating-point steps in `program/numbers.c` is that of OpenBLAS 0.3.34 and of numpy 2.5.3 (both BSD 3-Clause License), found by comparing results; their notices stand in the head of that file. The functions `sqrt` and `fma` come from the reader's own C library, everything else from the reader's own numpy.

## What does not repeat to the byte

Nothing. The heads `/-! .. -/` name the program that first wrote the files; they are stored in the compiled files and stay as they are.

## The texts

In the packs of the 21,907 texts the heads of the 9,475 files `PEGC.T..` are written neutrally (neutral head), with the same number of lines; the table beside the packs has the sums of the texts as they stand there.
