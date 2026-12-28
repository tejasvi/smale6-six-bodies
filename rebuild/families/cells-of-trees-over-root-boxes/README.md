# Cells of the trees over a root box

This folder writes the 491,194 Lean files `C147E.<tree>c<n>`, `C147E.<tree>b<n>` and `C147E.<tree>bc<n>`: 4,749,274 certificates, one for each box of three real parameters, up to a dozen in a file. All of them stand in input 33, below the theorem `D3ASM1.LastThmR23`. The trees that join them are the texts of the folder `trees-over-root-boxes-as-texts`.

## What the files say

A chart writes the ten equations of a central configuration of four bodies (`Z10`, masses 1, m1, m2, m3, over the complex numbers) as ten polynomial equations in ten complex unknowns with three real parameters. A zero of a chart is followed over a root box of the parameters; the root box is cut into the boxes of these files (`c`: the boxes of the tree, `b`: small boxes around the places where two neighbouring boxes meet). For each box a file holds, inside `namespace C<number>`,

* `D`: centre and half widths of the box, the packed centre polynomials `cenSt` (degree 6 in the parameters, 84 coefficients for each unknown) and ten outer radii, each written for the real and for the imaginary part, as whole numbers with the unit 2^-64;
* `ySt`: an approximate inverse of the derivative, 10 x 10 polynomials of degree 3;
* `chkF` (in older files `chk`): one test of these numbers in integer arithmetic, which the kernel computes;
* `ok : okLs ck.. D`: what follows from it. Over every point of the box the ten equations of the chart have exactly one zero within the radii around the centre polynomials, it lies strictly inside, and every point of this neighbourhood satisfies the side condition of the chart;
* `L`, `o : okS8 ck.. L`: the cell with the box of whole numbers inside it that the trees use, and the same statement for it;
* in many files `k : killedS ck.. P L`: every zero of the ten equations that lies in this neighbourhood, at masses of that box, has the property `P` (`KQ2`, `TriHoldQ` and others). That a zero with such a property belongs to no solution of the problem is proved in other files.

## How to call it

    bash make.sh C147E.UC1197Q8c26 OUT             one file
    bash make.sh --list NAMES OUT 8              every module named in the file NAMES, here on 8 processors
    bash make.sh --all OUT 64                    all files, some 667 GB
    bash make.sh --sums 64                       module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                         the names of all modules

It needs Python 3.8 or later with numpy (any version: numpy only keeps the tables) and a C and a C++ compiler (`cc`, `c++`; environment `CC`, `CXX`). The first call compiles `program/numbers.c` and `program/fit_numbers.cpp` into a folder `cells_<user number>` below the temporary folder (`TMPDIR`; another place: environment `BUILD`), nothing is written into this folder; the name of a compiled file holds the checksum of its source and the kind of the processor, and calls side by side do not disturb each other. Each call first computes one cell of each kind and compares it with `data/known_answers.txt`; if a compiler gives other digits, the program stops with a sentence and code 3. Nothing outside this folder is read. One file takes a few seconds, mostly for reading the tables; all files took 24 minutes on 114 processors (43 processor-hours).

## Where the numbers come from

They were searched, not derived: a program followed the zero to the middle of the box, carried it by Newton's method to 9 x 9 x 9 nodes in the box, fitted the ten unknowns by polynomials of degree 6 and the inverse of the derivative by polynomials of degree 3, rounded all coefficients to whole multiples of 2^-64 and looked for radii with which the exact test passes. These 5,680 numbers of a cell depend, in their last digits, on every bit of the start root and on the order in which a matrix library took its sums.

* For 3,512,142 of the cells the start root is known with all its digits. The table keeps it (20 doubles), and `program/tube_numbers.py` with `program/numbers.c` repeats the computation in a fixed order of operations. Three orders were met, one for each kind of processor that made the texts; the table names the order. The digits are then the same on every processor.
* For the other 1,237,132 cells the start root is lost. The table keeps the root rounded to 2^-20, `program/fit_numbers.cpp` makes the same fit from it, and the table corrects each of the 5,680 numbers by a difference in units of its last place.

Everything else of a text (boxes, radii, tests, properties, the head) is the frame; the table keeps it as it is.

* `data/index.tsv.xz`: table, place and lengths of each block, and the names of its files;
* `data/cells_<k>.xz`: 8 tables, 14.3 GB. They are large and lie apart from this folder; `DATA.tsv` names each with its size and SHA-256. They belong into `data/`. `program/tables.py` explains them at its beginning;
* `data/charts.txt`: the equations of the 3,037 charts as straight-line programs, the lists `body` and `outB` of the chart modules (`C147TB.Ch..`, three of `HBT0K.Ch..`);
* `data/fit_ab.txt`, `data/fit_c.txt`, `data/nodes_6_3.txt`: the nodes and the matrices of the least-squares fit;
* `data/known_answers.txt`: one cell of each kind with the checksum of its numbers.

`program/numbers.c` names its sources in its head.

## Same bytes

All 491,194 files were printed (`--sums`) by this folder as it stands here, in an empty place without network under a bare Debian 13 (g++ 14.2, Python 3.13.5, numpy 2.5.3) on an Intel processor, and the checksums held against the list of the Lean sources: all 491,194 are the same. On an AMD processor 1,382 files, one of each of 882 kinds of trees and 500 by lot, came out the same. The six known cells also came out right with the programs built for the oldest 64-bit processors, without a fused multiply-add. 48 calls, 24 at the same moment, into one place gave 48 right files.

The check can fail: one bit of a start root changed (6 files) or one difference changed by one unit (6 files) gave a text with another checksum each time, and `numbers.c` compiled with `-Ofast` was refused by the known answers.

The heads of the files name, by short words, the programs that wrote them first and their tables. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0. Lean reads nothing but the imported modules while it compiles such a file.
