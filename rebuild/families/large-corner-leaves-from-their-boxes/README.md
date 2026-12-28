# Large corner leaves from their boxes

This folder writes 26,965 Lean files of the package `GBQ1E1C`, 180 GB of text, out of tables of 0.6 GB. They are used in input 3, below the module `RCSA1.E1OfDiagV1`.

## What a file says

The files hold numbers; only 14 of them hold theorems too. They belong to the corner `rho3 >= 34`, `rho2 >= 32 rho3` of the parameters. Near it the system of the statement is written in charts: `N` = 6 or 7 polynomial equations in as many complex unknowns, with three real parameters `sig`, `rho`, `tau`. `sig` and `rho` are powers of `1/rho3`, `rho3/rho2` or of their quotient, `tau` (in some charts the tangent of a third of its angle) gives the weights of the class. The equations of a chart are in the module `GBQ1E1C.C5.<class>.<chart>.Base`.

A name is `GBQ1E1C.<series>.L.<cell>.<class>.<chart>_<branch>` or, for charts whose cells are cut in the coordinates of the cell itself, `GBQ1E1C.C8.LC. ..`. One file has all boxes of one chart over one cell, for all solutions of one branch that are followed there: from 6 to 51,248 boxes, 12,031,909 in all.

For every box there is a **certificate**. All its numbers are whole numbers that stand for multiples of 2^-80:

| numbers | what they are |
|---|---|
| 3 and 3 | centre and half widths of the box |
| 2 N | the solution `c` of the equations at the centre, real and imaginary parts |
| 2 N | radii |
| 6 N | the slopes of the solution along the three parameters |
| 4 N^2 | an approximate inverse `Y` of the matrix of derivatives at the centre, as a real matrix of 2 N rows |
| 12 N^2 | the slopes of `Y` along the three parameters |

These 642 or 860 numbers are packed into one long whole number (`Ps`; in long files in pieces of 4,096, `Ps_c0`, `Ps_c1`, ..), each in a field of `W` binary digits. `CBs` has the ends of the boxes, `RsL` for every solution that the file follows five rectangles in the complex plane; `cbOf` and `ROf` read them.

The tests on these numbers stand elsewhere, in the files `GBQ1E1C.<series>.LP. ..` and `GBQ1E1C.C8.LPC. ..` (folder corner-cells-roots-tiles-and-checks): there Lean's kernel computes them, and from them it follows that over every place of the box the equations have a solution within the radii. In 14 files `GBQ1E1C.C5.L. ..`, printed first, the lines with the tests (`c0`, `c1`, ..) stand in the same file, as words that the table keeps.

## How the program finds the numbers

For each box it computes, out of the box and the equations of the chart:

1. the solution at the centre, by Newton's method in arithmetic of 113 binary digits, rounded to 80 places;
2. in double precision the inverse `Y` there, and the slopes of the solution, `-Y` times the derivatives of the equations by the parameters;
3. the slopes of `Y`: for each parameter `-Y D Y`, where `D` is the difference of the matrix of derivatives at two points on both sides of the centre, divided by their distance.

These are the steps of the program that first made the certificates, in the same order. **Radii and rectangles are not computed: they are stored**, and the program makes no test of any kind. A wrong number in the tables cannot give a wrong theorem: Lean computes every test again.

* `program/make.py`: finds the table of a file and writes the text.
* `program/table.py`: says how the tables are built, and puts a text together.
* `program/charts.py`: turns the formulas of a chart into a list of single operations.
* `program/numbers.c`: runs these lists and does the steps above. The order of the operations in products and inverses is the one of OpenBLAS; its notice and the one of NumPy stand in the head of the file.
* `data/charts.txt.xz`: the formulas of the 78 charts: the equations and their derivatives.
* `data/index.tsv`: for every table the number of its files, the first and the last one, and the number of its certificates.
* `data/tables/<number>.tab.xz`: for every file its text without the long numbers, the boxes, for every solution the place where Newton's method begins, and the radii.

40 of the certificates do not come out in this way; the tables keep them whole. In 276,952 others the library that first made the numbers had rounded a power to the neighbour of the nearest double; the tables say in which.

## How it is called

    bash make.sh GBQ1E1C.C8.LC.c144_h.mx1.Q48Adev_em_sm_Am OUT
    bash make.sh all:GBQ1E1C.C8.LC.c144_h OUT
    bash make.sh all:GBQ1E1C OUT 64
    bash make.sh --list

The first line writes `OUT/GBQ1E1C/C8/LC/c144_h/mx1/Q48Adev_em_sm_Am.lean`; with `all:` in front of a beginning of names it writes all files that begin so, with a number behind it in so many processes at once. It needs `python3` (3.8 or later) with its standard library and `gcc` (`CC=..` names another one; it has to know arithmetic of 113 binary digits), nothing else, and reads nothing outside this folder (`INPUTS.tsv`: none). A certificate takes one to two thousandths of a second: a tenth of a second for a file of the usual size (56), some two minutes for the largest one; all files together take some six processor hours. The largest text has some 700 MB; 64 processes at once needed 20 GB of memory together.

## The same bytes on every machine

`numbers.c` does every step in double precision in one fixed order, with its own fused product, so nothing depends on the processor, on a library or on its version. The certificates were first made on two kinds of processors, where the matrix library adds in different orders; the table says for each of them which one is meant. Before the first text the program computes two certificates and holds them against a sum; if a compiler has changed the order of the operations it says so and stops with code 3.

**Compared.** Every one of the 26,965 files was written once by this folder, with nothing but Python 3.13 and its standard library and the C part built by gcc 15.2, on an AMD processor with AVX-512, and its SHA-256 compared with the list of Lean sources: 26,965 the same, none other, none missing. 153 files by lot, with 42,866 certificates in 59 charts, were written once more with a build that uses no fused instruction and no AVX: the same bytes.

## Compiling

Lean 4.35.0. The options of these files were not collected; `MAP.tsv` has the usual ones with a question mark. A file reads nothing but its two imports, `GBQ1E1C.LeafC` and the `Base` file of its chart. The first comment of a file names the program that printed it, and its maker, by short names without another meaning; it stays because Lean keeps this comment inside the compiled file.
