# Cells of the outer band, one zero at a time

One program writes the package `BDA` of input 33: 'cells' and the boxes that they fill, over the outer band of masses (`LFAM.HBD1`: 4/3 <= m1 <= 128/13, m1 <= m2, 512 m2 <= m3; and `G1LF.HLow 1 1`, its strip 1 <= m1 <= 4/3). Near the edge where the large masses go to infinity the masses are given by three small parameters (a *chart*: `LWB0`, `LWC`, `W2`, `W3`, `W4`, `W5`), and the unknowns are ten complex numbers.

* `BDA.<list>c<job>_<k>`: up to 26 cells. A cell is a box of the three parameters with a polynomial for every unknown, an approximate inverse and radii, all as integers. `ok` says that over the cell there is exactly one zero within the radii (row test `rowRinF`, by `decide +kernel`), `kill` that this zero has the property `T1P` (GBC127A1.TP.T1P).
* `BDA.<list>t<job>`: larger boxes that such cells fill, as trees with the test of every wall between two cells: `q<i>` the tree, `g<i>` its test, `z<i>` the property `T1P` at every zero in it.

A *list* is one zero over one part of the band in one chart; a *job* is a few boxes of it.

## How it is called

    bash make.sh BDA.ZQqt6 OUT

writes `OUT/BDA/ZQqt6.lean` and the other files of the same job (here `ZQqc6_0`). It needs a C compiler and `python3` with `numpy`. It reads nothing outside this folder (`INPUTS.tsv`: none). About 5 seconds a job. Many files at once: `PK2K=pk2k.so DIGITS=digits.so python3 program/write_files.py OUT @LIST LANES`, one module a line, with the two C files compiled as in `make.sh`.

* `program/write_files.py`: finds the job of a module, makes the settings, calls the writer.
* `program/write_a.py` .. `write_e.py`: the writer in its five forms, as they were used one after the other; they differ in the charts that they know, in how a cell that does not pass is tried again, and in the head of the text. For a cell: Newton from the approximate zero, the zeros at Chebyshev points of the box, polynomials through them, rounded to integers, the exact row test. For a box: a search for the tree whose walls all pass.
* `program/certificates.py`, `program/kit/`: that arithmetic in Python and (`pk2k_v1.c`) in C, the same integers that Lean makes; `digits.c`, `digits.py`: the steps in double precision, see below.
* `program/charts/`: the equations of the six charts.
* `data/cells/<list>.jsonl.xz`: one line a job: its boxes, and for every cell the centre, half widths, an approximate zero, degrees. They were searched: a cell whose test fails is halved.
* `data/jobs.tsv`: list, job, form of the writer, chart, region, kind of last digits.
* `data/fit.xz`: the constant matrices of the fits, a row for every kind of last digits.

## The last digits

The polynomials are floating-point fits. A matrix library chooses the order of its sums, and which products are fused with a sum, by the processor, the C library has its own last digits for the length of a complex number and for powers, and the last digits of the files follow. The files were made with `numpy` 2.5.3 and glibc 2.43 on processors of three kinds; `data/jobs.tsv` names the kind of every job:

| in `data/jobs.tsv` | made on |
|---|---|
| `amd512` | AMD with AVX-512 |
| `intel512` | Intel with AVX-512 |
| `avx2` | processors with AVX2 only |

`program/kit/digits.c` does every such step (values and derivatives of the equations, Newton's method, inverses, linear systems, long sums) in the fixed order of the kind, and the constant matrices stand in `data/fit.xz`. The few powers where that C library did not give the number rounded once stand in `data/powers.tsv`, and eight where numpy's loop over an array with AVX-512 did not and a file hangs on it in `data/array_powers.tsv`. So the published bytes come out on every processor of the kind x86-64, without a setting; tried with `numpy` 2.2.6 and 2.5.3 and with glibc 2.41 and 2.43. It has to be compiled with `-ffp-contract=off`, as `make.sh` does. `make.sh` tries the compiled files first and ends with code 3 and one sentence when a compiler does not keep the order.

In `digits.c` the order of the operations is that of OpenBLAS and `numpy` (BSD licence); `length.c`, the length of one complex number, is taken from the C library glibc (LGPL-2.1-or-later). Their notices stand in the heads of the two files.

## What was run

Every job was run with these programs as they stand here, on one machine (an AMD processor of the kind Zen 5, 64 processes, 11 processor-hours): 44,747 files of 22,049 jobs, all with the published SHA-256: 17,648 of the kind `intel512`, 15,356 `avx2`, 11,743 `amd512`. Every job was run a second time as an older processor would do it (`numpy` without AVX2 and AVX-512, `digits.c` without fused instructions): all the same. 320 files, drawn by lot over all kinds of jobs, were written on an Intel processor, and 101 with `make.sh` in a plain Debian 13 (Python 3.13.5, glibc 2.41, g++ 14.2), once with `numpy` 2.5.3 and once with 2.2.6: all the same.

The other 31 files go out as texts (`texts.list`): 24 files `BDA.ZAsk<n>` with the property `T1P` for cells where the first test of it had failed; two jobs whose list of cells is lost (`ZBXr`, `ZVVw`); and one job (`ZCD`, number 63) of whose three files the program gives only one with our digits.

The head of every text names its maker and program, as the published text does.
