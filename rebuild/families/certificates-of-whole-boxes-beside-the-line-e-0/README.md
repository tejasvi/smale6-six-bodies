# Certificates for whole boxes of the strip beside e = 0

This folder writes 5,181 Lean files, the modules `PKS.L..`: 26,334 certificates, one to ten in a file, mostly four or ten. They stand below `HBN1I.R12.HLV1` (inputs 24 to 27) and `D3ASM1.LastThmR23` (input 33). The other files of the package `PKS` are written by the folder `neck-tubes-from-their-boxes`.

## What a file says

Two charts, `PKS.ChNL` and `PKS.ChSL`, write the equations as eleven equations in eleven complex unknowns with three real parameters. Each certificate stands in a namespace `C<number>` of its file and treats one box of the parameters. It consists of whole numbers in units of 2^-64:

* `pcs`: centre and half widths of the box;
* `cenSt`: a centre for each unknown, a polynomial of degree 6 or 8 in the parameters;
* `ySt`: an approximate inverse of the matrix of derivatives, 11 x 11 polynomials of degree 3 or 4;
* `radN`, `rinN`: an outer and an inner radius for the real and for the imaginary part of each unknown;
* `ok`: the test `PKL.Fast.certOKF` answers yes on these numbers; the kernel computes it. Other files draw from it that over every point of the box the equations have exactly one solution within the outer radii around the centre.

## Use

    bash make.sh PKS.LzA1S0800 OUT              writes OUT/PKS/LzA1S0800.lean, in one or two seconds
    python3 program/cells.py --list FILE OUT    the same for all modules named in FILE, one a line; .1 seconds a certificate
    python3 program/cells.py --sums FILE        writes no text: name and SHA-256 of the text of each module of FILE

Python 3 with its standard library and a C++ compiler are enough; no other package, no network. For long lists cut the file into parts and start one process a part; set the variable `CELLS_WORK` to one common folder, then the C++ program is compiled once.

## How it works

Centre and inverse were computed by a numerical program: Newton's method at (degree + 3)^3 nodes of the box, the inverse of the matrix of derivatives there, and a least-squares fit by polynomials, all in double precision. The last digits depended on the start value, on the processor and on the library for linear algebra. `program/fit_numbers.cpp` does the same computation in a fixed order of plain double operations, from the box and the solution rounded to 20 binary digits; it gives the same numbers on every machine. The tables hold the box, the rounded solution, the radii, and for every number of the text the difference between it and the computed one, in units of the last place of a double. The program adds the two and writes the text, a row of fixed pieces with gaps for names and numbers. `program/cells.py` describes the tables at its head. (The same program with other tables stands in the folder `tube-cells`.)

* `data/cells-00.xz`, `data/cells-01.xz`: the certificates, the first file those of the samples; 432 MB in place of 5.1 GB of texts;
* `data/pieces.jsonl.xz`, `data/modules-00.xz`, `data/places.tsv.xz`: the fixed pieces, one line for every file, and the places of the certificates;
* `data/programs.txt.xz`: the equations of the two charts as straight-line programs, out of the chart modules;
* `data/matrices_*.txt.xz`: nodes and least-squares matrices for each pair of degrees, in three versions (a, b, c) as three kinds of processors had computed them.

## Same bytes

All 5,181 files were written by this folder as it stands here, in an empty place without network under a bare Debian 13 (g++ 14.2, Python 3.13.5), once on an Intel and once on an AMD processor, and the checksums held against the list of the Lean sources: all are the same both times. 32 calls of `make.sh`, 24 at the same moment, into a place with a space in its path gave 32 right files. The check can fail: with one constant of one chart changed in `data/programs.txt.xz` the two files tried of this chart came out with another checksum, and one of the other chart with its own.

## What Lean reads

Only the imported modules, the two charts and the kit for polynomials in fixed-point numbers. Lean 4.35.0, one thread; whether the files were compiled with `-DElab.async=false` was not noted, therefore the question mark in `MAP.tsv`.

The head of a file names the program that wrote it and the working names of its certificates. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.
