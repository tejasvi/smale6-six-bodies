# Records of piece boxes, their tests and their covers

A program with one small table. It writes all 430,863 Lean files of the package `HRA2N`. As texts they would be 10 GB packed; the table has 0.7 MB.

    bash make.sh HRA2N.G1__1.Data OUT

writes the 32 files of the box `G1__1` to `OUT/HRA2N/G1__1/`. One call a box is enough; the package has 7,309 boxes with 32 to some hundred files each.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

For each box of the parameters there is one group of files, `HRA2N.<box>.<part>`:

* `Data`, `DataR0`, `DataR1`, ..: the records of the solutions on the box, as integers;
* `Ck0`, `Ck1`, .., `CkB`: integer tests on the records, checked by the kernel;
* `Cells0`, ..: the cells of the box, each inside the stated region;
* `Cov`: the cells cover the box;
* `Pdl`, `PdlR0`, .., `UDat`, `Leaf`: the parts that join them for the file above, `NPCOWN1`.

## How the program works

`program/make.py` takes the row of the box out of `data/boxes.tsv.xz` (its seven fractions, how the four classes that another package treats are treated, two sizes of the files, and eight whole numbers from that package) and calls four programs of `program/lib/` one after the other:

* `n1prod_v4.py` with `core_census_v3.py`: finds the solutions at the centre of the box with many digits, and for each class a record on the box; where a test fails the box of the class is halved;
* `n1piece_v2.py`: puts the records on the cells of the box;
* `n1uinf_v1.py`: widens the record of the outer solution;
* `emit_np_v7.py`: writes the texts.

`program/taylor.c` with `lib/fast_taylor.py` does the arithmetic of the integer tests (expressions with a linear and a quadratic part and an error) in C, with the same whole numbers as `lib/gk_tm2_v1.py`, about ten times faster.

The programs are the ones that made our files, as they stood; only comments were taken out.

## The last digits

Most numbers come from mpmath (60 digits and more) and from whole numbers. A few steps solve small systems of equations with numpy, and numpy takes the order of the operations, and with it the last digit, from the processor. Our files were made on processors with AVX-512. `program/same_linear_algebra.py` with `program/fixed_linear.c` solves these systems in plain C in that order, so the processor of the reader does not matter. It needs a C compiler (`cc`); without one numpy does it, and on a processor without AVX-512 some of the files `DataR..` get other last digits.

## Versions

Python 3.14.4 or 3.13.5, numpy 2.5.3, mpmath 1.3.0, python-flint 0.9.0 (FLINT 3.6.0) on Debian 13.

Tested: 90 boxes drawn at random with the arithmetic in Python on a processor with AVX-512, 6,301 files, and 12 of them with the C programs in a plain Debian 13 (Python 3.13.5, g++ 14.2) with the AVX-512 parts of numpy switched off, 566 files; one also under Ubuntu 26.04 (Python 3.14.4, numpy 2.5.5). Every text had the sum of our list. After that all 430,863 files of the 7,309 boxes were written with this program (processors with AVX-512, Python 3.14.4, 141 processor hours together) and compared: every one had the sum of our list.

A box takes some ten seconds to a few minutes on one processor with a C compiler, ten times longer without one. For many boxes: `COMPILED=LIB bash make.sh NAME OUT` compiles the C programs once and keeps them in the folder `LIB`.

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
