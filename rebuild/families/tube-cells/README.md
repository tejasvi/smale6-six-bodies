# tube-cells

Lean texts of 974,406 files of the packages PK2 and PKC with 2,149,329 certified cells: the files that hold the numbers of the cells.

A cell is a box of three real parameters for a system of N complex equations (its chart, a module of its own). Its certificate consists of whole numbers in units of 2^-64: the box, for each unknown a polynomial in the three parameters (the centre), an approximate inverse of the matrix of derivatives (polynomials too), and an outer and an inner radius for each real coordinate. It shows, for all parameters of the box: within the outer radii around the centre the system has exactly one solution (theorem tube), and every solution there lies within the inner radii (theorem loc). There are three kinds of files:

- 599,271 files with the numbers of one cell (names/numbers-of-one-cell.txt.xz). The row test and the tube theorem of such a cell B stand in files of their own, PK2.BK, PK2.BR and PK2.BT, which are written by the folder tube-cells-fixed-parts.
- 368,635 files with one or several whole cells (names/whole-cells.txt.xz): numbers, row test and tube theorem of each cell behind one another.
- 6,500 files of package PKC with up to ten cells in a shorter form (names/light-cells.txt.xz): the numbers of each cell and its row test (theorem ok), computed with a program of the chart in which equal parts are joined.

## Use

    bash make.sh PK2.E3NBJB100155 OUT            writes OUT/PK2/E3NBJB100155.lean, a few seconds
    python3 program/cells.py --list FILE OUT     the same for all modules named in FILE, one a line; .02 to .2 seconds a cell
    python3 program/cells.py --sums FILE         writes no text: name and SHA-256 of the text of each module of FILE

Python 3 with its standard library and a C++ compiler are enough; no other package, no network. Long lists: cut the file into parts and start one process a part; set the variable CELLS_WORK to one common folder, then the C++ program is compiled once.

## How it works

Centre and inverse were computed by a numerical program: Newton's method at (DC+3)^3 nodes of the box, the inverse of the matrix of derivatives there, and a least-squares fit by polynomials of degree DC (centre) and DY (inverse), all in double precision. Its last digits depended on the processor and on the library for linear algebra. So program/fit_numbers.cpp does the same computation in a fixed order of plain double operations, from the box and the solution rounded to 20 binary digits; it gives the same numbers on every machine and with every compiler. The tables hold the box, the rounded solution, the radii, and for every number of the text the difference between it and the computed one, in units of the last place of a double. The program adds the two and writes the text, which is a row of fixed pieces with gaps for names and numbers.

## What is in the folder

- program/cells.py: writes the texts; the form of the tables is described at its head
- program/fit_numbers.cpp: the computation of centre and inverse
- data/pieces.jsonl.xz, data/modules-00.xz, data/places.tsv.xz: the fixed pieces, one line for every file, and the places of the cells in the large tables
- data/programs.txt.xz: the equations of the charts as straight-line programs, taken from the chart modules
- data/matrices_*.txt.xz: nodes and least-squares matrices for each pair of degrees, in three versions (a, b, c) as three kinds of processors had computed them
- data/cells-00.xz: the cells of the samples; data/cells-01.xz and so on: all other cells. These are large and lie outside of this folder; DATA.tsv has their names, sizes and SHA-256
- names/: the names of all files that this folder writes, one list for each line of MAP.tsv
- samples/: three texts as the program writes them

## What was compared

All 974,406 texts were written once by this program out of these tables, and their SHA-256 compared. 971,500 are the same as in the published list of Lean texts. In 2,906 texts (names/whole-cells-other-head.txt.xz) one reference was taken out of the stored first comment, nothing else, no line more or less: data/new_sums.tsv gives for each the sum of the published text and the sum of the text as it is written here; all were written with these sums. The compiled files of these texts differ from the first ones only in the stored comment.

## What does not repeat

Nothing: the same text byte for byte on every machine. The fit was tested with four settings of the compiler (from no optimisation to the newest vector instructions) and on processors of two makers.

## What Lean reads while it compiles such a file

Only the imported modules: the chart and the kit for polynomials in fixed-point numbers. A file with the numbers of one cell compiles in seconds; it has no theorem on the solutions. A file with whole cells takes the time of the kernel's computation, some seconds to a few minutes a cell.

## The comment at the head of a file

Lean stores the comment /-! .. -/ of a file in the compiled file. It names the program that wrote the file, a table or a working name of its maker. It is kept as it was, because the compiled file would be another one without it; only in the 2,906 files named above one reference was taken out.
