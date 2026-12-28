# Light cells of the pair boxes

This folder writes 70,440 Lean files: `PK2.TPB<BOX>L`, `PK2.T9PB<BOX>L` (35,220 certificates) and `PK2.TPB<BOX>`, `PK2.T9PB<BOX>` (35,220 files with what follows from them). They stand in input 33, below `D3ASM1.LastThmR23`. The folder `light-cells-of-tip-charts` does the same for single solutions.

## What the files say

A chart writes the equations of a central configuration of four bodies with the masses 1, m1, m2, m3, over the complex numbers, as ten equations in ten complex unknowns with three real parameters. A *pair chart* writes two solutions of a chart together, as twenty equations in twenty complex unknowns. A pair box is a box in the parameters. A file `..L` holds its certificate in whole numbers (unit 2^-64):

* `pcs`: centre and half widths of the box;
* `cenSt`: a centre for each unknown, a polynomial in the parameters (degree 2, 5, 6 or 8 at most);
* `ySt`: an approximate inverse of the derivative, 20 x 20 polynomials of lower degree;
* `radN`, `rinN`: outer and inner radii, for each unknown one for the real and one for the imaginary part;
* `okF`: one test of these numbers in integer arithmetic, which the kernel computes.

The file without `L` turns the test into the statement `tube`: over every point of the box the pair chart has exactly one zero within the outer radii around the centre.

## How to call it

    bash make.sh PK2.TPBR54JB000L OUT     one file
    bash make_many.sh NAMES OUT 16        every module named in the file NAMES, here on 16 processors
    bash make.sh --all OUT 16             all files, some 12 GB, here on 16 processors
    bash make.sh --sums 16                module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                  the names of all modules

It needs Python 3.8 or later without further packages, the program `zstd` and a C++ compiler (`c++`, `g++` or `clang++`). The first call compiles `program/fit_numbers.cpp` into a folder `build`. It is made for the processor at hand: remove `build` when you take the folder to another machine. Nothing outside this folder is read. When a large table is missing or did not arrive whole, the program says so in one sentence and ends. All files together took 4 to 9 minutes on 58 processors of a busy machine.

## Where the numbers come from

They were searched, not derived. A program in floating point followed the two solutions to the middle of the box, solved the pair chart at (degree + 3)^3 nodes, fitted centre and inverse to these values by least squares, rounded everything to whole numbers and looked for radii with which the exact test passes.

The numbers of such a search depend on the start value and on the processor. This folder does not repeat the search. `program/fit_numbers.cpp` makes the same fit from the box and a rounded root, with plain double operations in a fixed order, so that every processor gives the same digits; the table holds only the differences to the numbers of the certificate, in units of the last place. A text then comes out byte for byte. (Tried with four builds of the program: for the oldest 64-bit processors, for newer ones with and without AVX-512, and without any optimization by the compiler; the digits were the same.)

* `data/index.tsv.zst`: for each box the place of its block;
* `data/pairs_0.xz`: blocks of up to 60 boxes (LZMA), 1.0 GB, 28 KB a box in place of 347 KB of text; `program/pair_cells.py` explains them at its beginning. This file is large and may lie apart from the folder; `DATA.tsv` names it with size and SHA-256, it belongs into `data/`;
* `data/known_answer.txt`: one cell and the checksum of its numbers. The program is tried on it right after it is compiled and stops with a sentence if this compiler gives other digits;
* `data/charts.txt`: the equations of the charts as straight-line programs, the lists `body` and `outB` of the modules `PK2.ChartT9..`;
* `data/matrices_<a>_<b>.txt`: the nodes and the two least-squares matrices for centres of degree a and inverses of degree b;
* `data/second_half_TPB.txt`, `data/second_half_T9PB.txt`: the text of the files without `L`, with places for box and chart.

## Same bytes

All 70,440 files were written by this folder as it stands here (`make_many.sh`), in an empty place without network under a bare Debian 13 (g++ 14.2, Python 3.13.5; processor AMD Zen 4), and the SHA-256 of the written files held against the list of the Lean sources: all 70,440 are the same. An earlier run with the program compiled by g++ 15.2 gave the same. On an Intel processor with AVX-512 all 70,440 came out the same as well, and on an AMD processor without AVX-512 14 modules drawn by lot. The three files in `samples/` also came out the same on a processor of another kind (AMD Zen 5) with g++ 15.2.

The check can fail: one difference changed by one unit, or one digit of a root, gives a text with another checksum (tried in six places of the table).

The heads of the files name, by short words, the programs that wrote them first. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads nothing but the imported modules while it compiles such a file.
