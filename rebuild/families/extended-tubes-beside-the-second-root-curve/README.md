# extended-tubes-beside-the-second-root-curve

Lean texts of the 5,343 files of package C1XT (input 3), with 10,411 certified cells.

Input 3 follows tubes of solutions along root curves. A tube is given over a box of three real parameters. To close the sides of the tubes beside the second root curve one also needs angles of the solution, which the system of the tube does not contain. A file of this package therefore takes a part of the box of such a tube and adds unknowns to its system. The larger system (its chart, a module of the packages C1XC and C1PX) has 9, 13, 14, 16 or 17 complex unknowns. The files C1XS read the angles off here and close the sides.

A cell is a box of three real parameters for one of these systems. Its certificate consists of whole numbers in units of 2^-64: the box, for each unknown a polynomial in the three parameters (the centre), an approximate inverse of the matrix of derivatives (polynomials too), and an outer and an inner radius for each real coordinate. It shows, for all parameters of the box: within the outer radii around the centre the system has exactly one solution (theorem tube), and every solution there lies within the inner radii (theorem loc). Most files have one cell, some up to 62.

## Use

    bash make.sh C1XT.C25mix3L29x004 OUT         writes OUT/C1XT/C25mix3L29x004.lean, a few seconds
    python3 program/cells.py --list FILE OUT     the same for all modules named in FILE, one a line
    python3 program/cells.py --sums FILE         writes no text: name and SHA-256 of the text of each module of FILE

Python 3 with its standard library and a C++ compiler are enough; no other package, no network. Long lists: cut the file into parts and start one process a part; set the variable CELLS_WORK to one common folder, then the C++ program is compiled once. All files together take about twenty minutes of one processor.

## How it works

Centre and inverse were computed by a numerical program: Newton's method at (DC+3)^3 nodes of the box, the inverse of the matrix of derivatives there, and a least-squares fit by polynomials of degree DC (centre) and DY (inverse), all in double precision. Its last digits depended on the processor and on the library for linear algebra. So program/fit_numbers.cpp does the same computation in a fixed order of plain double operations, from the box and the solution rounded to 20 binary digits; it gives the same numbers on every machine and with every compiler. The tables hold the box, the rounded solution, the radii, and for every number of the text the difference between it and the computed one, in units of the last place of a double. The program adds the two and writes the text, which is a row of fixed pieces with gaps for names and numbers. The same two programs, with other tables, write the files of the folder tube-cells.

## What is in the folder

- program/cells.py: writes the texts; the form of the tables is described at its head
- program/fit_numbers.cpp: the computation of centre and inverse
- data/pieces.jsonl.xz, data/modules-00.xz, data/places.tsv.xz: the fixed pieces, one line for every file, and the places of the cells in the large table
- data/programs.txt.xz: the equations of the 21 charts as straight-line programs, taken from the chart modules
- data/matrices_a_*.txt.xz: nodes and least-squares matrices for each pair of degrees
- data/cells-00.xz: the cells of the samples; data/cells-01.xz: all other cells (186 MB, outside of this folder; DATA.tsv has its size and SHA-256)
- samples/: three texts as the program writes them

## What was compared

All 5,343 texts were written by this program out of these tables, and their SHA-256 compared with the published list of Lean texts: all are the same, none is different.

## What does not repeat

Nothing: the same text byte for byte on every machine.

## What Lean reads while it compiles such a file

Only the imported modules: the chart and the kit for polynomials in fixed-point numbers. The kernel computes the row test of each cell; that takes some seconds to a few minutes a cell.

## The comment at the head of a file

Lean stores the comment /-! .. -/ of a file in the compiled file. It names the program that wrote the file, a table or a working name of its maker. It is kept as it was, because the compiled file would be another one without it.
