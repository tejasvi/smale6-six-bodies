# Cells of one solution in twenty-three charts, with their long numbers written small

152,411 Lean files of the packages `K35PBM` (78,275) and `TC7AQ` (74,136), input 33. Three more modules, the charts `TC7AQ.TC7AQ1V1`, `K35PBM.K35PLBQJ2` and `K35PBM.K35PLBQ96J2`, belong to the library and are not here.

## What the files say

A chart writes the equations of a central configuration with nine unknowns (`TC7AQ`), 18 unknowns, or 20 (one chart), and three parameters. A cell is a box of the three parameters with one solution over it. There are 21,051 cells, each in several files that share its name:

* the file without a letter behind the name: the box `pcs`, a polynomial `cenSt` for the solution, an approximate inverse `ySt` of the derivative, outer radii `radN` and inner radii `rinN`, all as whole numbers;
* `..R`: the test `check_row_rin`. In every row the defect of the polynomial plus the slopes times the outer radii is less than the outer radius and at most the inner radius. The kernel evaluates it (`decide +kernel`). In `K35PBM` it is put together from four parts: `..RA` for the defect, `..RB0`, `..RB1`, `..RB2` for three groups of columns, with the bounds of `..RS`;
* `..K`: the equations are well formed, and the box uses only the monomials of the kit;
* `..T`: the theorem `tube`. At every point of the box the tube of outer radii holds exactly one solution of the equations of the chart. The theorem `loc` says that every solution in it lies in the tube of inner radii;
* `..H` (`TC7AQ`): the same for the equations as the cover names them, and seven named expressions have a positive real part at every point of the tube (`facts`);
* `..TF` (`TC7AQ`): the theorem `tubeFacts`, the form that the trees of the cover read. The tube is closed and lies over the masses of the box; the points near one of its solutions, over these masses, lie in it too; over each mass it holds only finitely many solutions.

20 files `K35PBM.K35P..J..` hold the equations of a chart as a straight-line program.

A box is mostly upright: each parameter has its own half width. In 5,621 cells of `K35PBM` it is slanted: a parameter then runs with several of the three coordinates of the box.

## What the program does

`bash make.sh MODULE OUT` writes the text of one module, `bash make.sh ALL OUT 8` writes all of them with 8 processes, `bash make.sh CHECK 8` makes all of them, writes nothing and compares every SHA-256 with `data/sums.tsv.xz`.

Nearly all bytes of a cell are the coefficients of its polynomials `cenSt` and `ySt`. They were found once by a least-squares fit in double precision. `program/cells.cpp` does this fit again from the box of the cell and the equations of the chart (`data/chart.txt`, made from the Lean files of the charts by `program/charts.py`), more exactly than double precision needs, and adds the stored differences to the saved numbers, some 14 binary digits each. All its operations stand in a fixed order and are plain double operations, so every processor gives the same whole numbers. The rest of a text is kept as it is. The head of `program/fill.py` describes the blocks in `data/`.

The program does not search new cells. It writes the saved ones: 5.2 GB of text out of 333 MB.

## Neutral head

In the 12,356 files `..TF` the first comment had a bracket behind the name of the module, with names of makers and a date. It is left out here; the number of lines and everything else are the same. `data/new_sums.tsv` has a line for each of them: module, SHA-256 in the list of Lean sources, SHA-256 of the text as this program writes it. With the old bracket put back every one of them has the sum of the list. Lean stores this comment, so a compiled file differs from ours there and nowhere else.

## What was compared

All 152,411 texts were written again from `data/`, and the SHA-256 was taken from the written bytes: each has the sum of the list of Lean sources, the files `..TF` the sum in `data/new_sums.tsv`. For 242 cells out of all 23 charts, slanted ones among them, the program was also built for processors without AVX-512 and for processors without FMA: the same texts.

## Versions

A C++17 compiler (g++ or clang++; `CXX` can name one) and Python 3.8 or later, no further packages. The options matter: `-ffp-contract=off`, and never `-ffast-math`. Compared with g++ 15.2 on x86-64 processors with AVX-512. One file takes some ten seconds, most of it for the compiler; for many files use `ALL`.

The program reads nothing outside of this folder (`INPUTS.tsv`: none).

## Compiling the Lean texts

Lean 4.35.0. Lean reads nothing but the imported files while it compiles them. The first comment of a text names the program that wrote it; these names mean nothing outside.
