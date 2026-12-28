# Cells of the mass ratios

677,585 Lean files of the package `FWSG`, written by one program: 655,533 files of 15,057 cells and 22,052 files of the 2,672 charts in which the cells lie.

The other files of the package stand elsewhere: those of further cells, written by another program, in `cells-of-the-mass-ratios-second-part`; 243 single files as texts in `cells-of-the-mass-ratios-single-texts` and the files of two cells in `single-files-as-texts`; the kit of the tests and some charts in the library.

A chart is named `C<u>_<a>_<b>_<c>`. In it the four masses are, up to a common factor, monomials in three parameters p0, p1, p2: a, b and c hold the exponents of p0, p1 and p2, one digit for each body (in a few charts a digit pair; `data/charts.tsv` spells them out there). u names the scaling of the ten unknowns, four for the places of the bodies and six for the pairs: `P`, or `S0` to `S3` and `Z0` to `Z3`, in which one body is measured in a scale of its own. A cell is a closed region of the parameters, a box or a box cut by planes in the logarithms of the parameters.

## What the files say

A cell is covered by a tree of boxes. For a given finite list of solutions there is, over every box, one tube for each of them: a polynomial of degree 8 in the parameters with explicit radii.

* `Hz..`, `Ho..`, `Hp..`, `Hr..`: certificates. Over its box the field equations have exactly one solution in the tube (`Hz`, `Ho`), exactly two (`Hp`) or three (`Hr`), for solutions that come close to each other, by a contraction test in whole numbers that the kernel evaluates; and a second test at every solution, that a property used by the files above holds there. `Ht..`, `Hq..`, `Hx..`, `He..`: the same, where the second test needs another form.
* `L..`: the numbers and the contraction test for the boxes of the `H..` file with the same ending, where they stand in a file of their own; the `H..` file then holds the second test. `D..`: numbers for the second test of a few boxes.
* `Hk..`: certificates for small boxes around points at which two neighbouring tubes are compared.
* `Jz..`, `Jg..`, `Jl..`: neighbouring boxes hold the same solutions over their common face.
* `Gc..`, `UZ.T..`: the tree of boxes and its leaves; `UZ.E..`, `UZ.X..`, `UZ.U..`: every two leaves that touch are joined.
* `UZ.V..`: the tree covers the whole closed cell. Its theorem `cell` is what the other files use: a finite list of tubes over exactly the closed cell, with the second test at every solution in them.
* `C<u>_<a>_<b>_<c>`: the field equations of the chart as a short program in whole numbers; with `J` and `J_ok` the same program with every common part written once, and that nothing has changed by it; with `K` that the program computes the equations. `Q<j>` and `T<j>` behind the name: the equations for two and for three solutions in one tube, which are told apart in the unknown j.

## How they are made

    bash make.sh FWSG.UZ.Vfc005ig6s1 OUT

writes that file below OUT, and with it all files of its cell (a cell is always written whole). `data/modules.tsv.xz` says to which cell a module belongs, `data/cells.tsv` how the cell is made. The tables `data/cells-01.zip` and so on hold for every cell the tree of boxes and, for every box, its place and one approximate solution at its centre in double precision; nothing of that is trusted. The cells of the samples lie beside them as single files in `data/cells/`. From there

1. `program/certificates.py` computes the certificates again: Newton's method at 11 x 11 x 11 points of the box, a fit of degree 8 for the solution and of degree 3 for the inverse of the derivative, and radii for which the test holds. Where radii were widened later so that neighbours meet, they stand in the data. For some boxes, about one in seven in the cells named `fc..` and few in the others, the first computation took another order of steps; there the table holds the differences to the certificate made here, in units of the last place, and in a few cells the certificate itself.
2. the step script of the cell's edition (`program/parts/step.*.sh`; the programs were improved while the cells were made, `program/editions.tsv` says which files belong together) finds the points at which neighbours are compared, writes the certificates as Lean texts in the cheapest form that passes, splits long files and writes the cover test.

A file of a chart is written from its name alone (`program/chart_texts.py`), in some seconds.

## What repeats, and on which machine

The files come out byte for byte. All 15,057 cells and all charts were written again with this program, each as a whole, and compared: every file has the bytes of the file in the proof. A second run of 495 of the cells in a bare Debian 13, on an AMD processor with AVX-512 too, gave the same bytes, 25,450 of 25,450 files. The last digits of a search in double precision depend on the machine, so for the same bytes one needs the same kind of arithmetic:

* Python 3.12 or later with numpy 2.5.3 (its own matrix library), on an x86-64 processor. Used here: Python 3.14.4 on an AMD processor with AVX-512, for all kinds.
* The column 4 of `data/cells.tsv` names the kind of processor on which the texts of a cell were first written: a = AMD with AVX-512, b = Intel with AVX-512, d = without AVX-512; the field `k` of a box in the cell file names the same for its certificate (`-` stands for a there). The program sets the matrix library to that kind. For the kinds a and b take an AMD processor with AVX-512, as here: on an Intel processor with AVX-512 three of the eight such cells that were tried came out with other last digits, while all four cells of the kind d and the charts were the same there. Without AVX-512 `make.sh` says so, leaves the choice to the library, and the text comes out with other last digits.
* The length and the square root of a complex number have other last digits in older C libraries than in the GNU C Library 2.43, which was used here; `program/kernel/same_digits.c` is laid in front of the system's library and gives the digits of 2.43 everywhere.
* `program/kernel/cellf_v1.c`, the fits in C, was compiled by gcc 15.2.0 with the options in its head. Another compiler may order the additions in another way, therefore its output `cellf_v1.s` stands beside it and is what is used; the machine code is then the same everywhere. `pk2k_v3.c` works in whole numbers only.

The cells of the kinds a and b need a processor with AVX-512. Without it many of their certificates come out with other last digits, and Lean refuses most of the light ones among these (files `L..`, 9 of 10 tried). The heavy ones passed (50 of 50), and so did one whole cell without light files, all 52 files of it written on one such machine; files of one cell compare numbers with each other, so a cell is always written whole.

One thing can differ from run to run: the small boxes (`Hk..`), and with them the joins that go through them (`Jg..`). Several processes look for them at the same time, and each first tries the boxes that it has found before. So the choice depends on the number of processes, which is the first number in column 8 of `data/cells.tsv` (it should stay as it is, whatever the machine), and in a few cells also on which process gets which task. Two cells, `qakc040ihcz2cy204fstxmtxoxmx` and `qakc105ixslZ1120atc102sum`, do not come out the same in every run for this reason; their files are the ones given as texts in `single-files-as-texts`. If the sum of such a file of another cell differs, write the cell again.

Time: a small cell takes some seconds, most cells some minutes on one processor; the longest took two to three hours. The largest cell (2,156 files) needs some 14 GB of free room below OUT while it is written; the large cells need some tens of GB of memory.

Lean 4.35.0. A file reads nothing and starts nothing while it compiles; its imports are the kit of the tests in the library, the files of its chart, and files of its own cell.
