# Light cells of the tip charts

This folder writes 211,854 Lean files: `PK2.T9C<BUNDLE>L` and `PK2.T9C<BUNDLE>H`. They stand in input 33, below `D3ASM1.LastThmR23`, under the region files `T9KFE.Tip<TYPE>W<BUNDLE>` of the folder `regions-of-tip-cells`.

## What the files say

A chart writes the equations of a central configuration of four bodies with the masses 1, m1, m2, m3, over the complex numbers, as ten equations in ten complex unknowns with three real parameters. A cell is a box in the parameters. `PK2.T9C<BUNDLE>L` holds, for up to ten cells of one chart, a certificate in whole numbers (unit 2^-64):

* `pcs`: centre and half widths of the box;
* `cenSt`: a centre for each unknown, a polynomial of degree at most 6 in the parameters (84 complex coefficients);
* `ySt`: an approximate inverse of the derivative, 10 x 10 polynomials of degree at most 3 (20 complex coefficients each);
* `radN`, `rinN`: outer and inner radii, for each unknown one for the real and one for the imaginary part;
* `okF`: one test of these numbers in integer arithmetic, which the kernel computes.

`PK2.T9C<BUNDLE>H` turns the test into statements (`tube`, `loc`): over every point of the box the chart has exactly one zero within the outer radii around the centre, and it lies within the inner radii.

| modules | number | content |
|---|---|---|
| `PK2.T9C<BUNDLE>L` | 105,927 | the certificates of 1,051,713 cells, 5,680 numbers a cell beside box and radii |
| `PK2.T9C<BUNDLE>H` | 105,927 | what follows from the test, no numbers |

## How to call it

    bash make.sh PK2.T9CZ1398SZP5ZA001L OUT     one file
    bash make_many.sh NAMES OUT 16              every module named in the file NAMES, here on 16 processors
    bash make.sh --all OUT 16                   all files, some 148 GB, here on 16 processors
    bash make.sh --sums 16                      module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                        the names of all modules

It needs Python 3.8 or later without further packages, the program `zstd` and a C++ compiler (`c++`, `g++` or `clang++`). The first call compiles `program/fit_numbers.cpp` into a folder `build`. It is made for the processor at hand: remove `build` when you take the folder to another machine. Nothing outside this folder is read. When a large table is missing or did not arrive whole, the program says so in one sentence and ends. All files together took 39 minutes on 58 processors of a busy machine, some 1.3 processor seconds a bundle.

## Where the numbers come from

They were searched, not derived. A program in floating point followed a solution to the middle of the box, solved the chart at 729 nodes of the box, fitted centre and inverse to these values by least squares, rounded everything to whole numbers and looked for radii with which the exact test passes.

The numbers of such a search depend on the start value and on the processor. This folder does not repeat the search. `program/fit_numbers.cpp` makes the same fit from the box and a rounded root, with plain double operations in a fixed order, so that every processor gives the same digits; the table holds only the differences to the numbers of the certificate, in units of the last place. A text then comes out byte for byte. (Tried with four builds of the program: for the oldest 64-bit processors, for newer ones with and without AVX-512, and without any optimization by the compiler; the digits were the same.) The tables take 8.7 GB, 8.2 KB a cell, in place of 137 KB of text.

* `data/index.tsv.zst`: for each bundle its chart, its cells and the place of its block;
* `data/light_0.xz` to `data/light_4.xz`: blocks of some 40 bundles (LZMA); `program/light_cells.py` explains them at its beginning. These five files are large and may lie apart from the folder; `DATA.tsv` names them with size and SHA-256, they belong into `data/`;
* `data/known_answer.txt`: one cell and the checksum of its numbers. The program is tried on it right after it is compiled and stops with a sentence if this compiler gives other digits;
* `data/charts.txt`: the equations of the charts as straight-line programs, the lists `body` and `outB` of the modules `PK2.ChartT9Tip<TYPE>W`;
* `data/matrices_6_3.txt`: the nodes and the two least-squares matrices;
* `data/heavy_half.txt`: the text of the files `..H` with places for bundle, chart and cell.

## Same bytes

All 211,854 files were written by this folder as it stands here (`make_many.sh`), in an empty place without network under a bare Debian 13 (g++ 14.2, Python 3.13.5; processor AMD Zen 4), and the SHA-256 of the written files held against the list of the Lean sources: all 211,854 are the same. On an Intel processor with AVX-512 every tenth module, 21,186 in all, came out the same as well, and on an AMD processor without AVX-512 14 modules drawn by lot. The three files in `samples/` also came out the same on a processor of another kind (AMD Zen 5) with g++ 15.2.

The check can fail: one difference changed by one unit, or one digit of a root, gives a text with another checksum (tried in six places of the tables).

The heads of the files name, by short words, the programs that wrote them first. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads nothing but the imported modules while it compiles such a file.
