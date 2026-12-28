# Tubes near root one

This folder writes 122,320 Lean files of the packages `NSF1L` (28,368) and `NSF1M` (93,952), byte for byte. They belong to 4,874 boxes in three real parameters. On every box they prove that a polynomial system has 120 solutions that are known, apart from each other and followed over the whole box. All of them stand below `SPSMGF.StageMGV3`, a step of inputs 24 to 27.

    bash make.sh NSF1M.MB14Mi3xmra2b7GCh0V1 OUT

writes that file and the other files of the same box below `OUT`. A file that stands there already is not made again. With `only` as a third word just the one file is written.

## What a file says

Five systems (charts `A14`, `B14P`, `B14M`, `C14P`, `C14M`) are given as straight-line programs in `data/charts.json`, the same ones, node by node, as in the Lean modules `QMM1.KTCoreQMM<chart>V1`. Eight kinds of unknowns occur, with 2 to 15 complex unknowns each.

A **tube** is a record of whole numbers over 2^60. It belongs to one box and one solution:

* centres: the unknowns as polynomials of degree at most 6 (48 boxes: 8) in the three parameters, 52 bits;
* radii: how far the solution can be from its centre;
* inverse: an approximate inverse of the Jacobian as polynomials of degree at most 3 (or 4), 32 bits;
* atoms: inequalities that hold on the whole tube and decide what the solution stands for;
* keys: 2 to 17 polynomials of the unknowns, with bounds, by which two solutions are told apart.

`NSF1L.<box>RecV1` holds the 120 records of a box, one for each solution, and one of the common unknown. `..Ch<c>V1` has the test of ten records each (Lean's kernel evaluates it), `..Sep<g>V1` the separation, `..V1` the result `piece`.

`NSF1M.<box>BaseV1` holds the box, the ranges of the keys and the rules for the pairs. Here a solution can have several tubes on parts of the box: `..Ch<c>V1` holds the records with their tests, `..V1` the trees that join them and the result `piece`.

## How it works

The table `data/boxes-*.xz` has one entry for each box: the box, how it is cut, a rough root (24 bits) at the centre of every tube, the radii, and corrections. The program

1. follows the root by Newton's method from the centre over a torus of 12 x 12 x 12 points and takes the polynomials from a Fourier transform (`program/tubes.c`);
2. adds the corrections. They are the last units in which the first calculation, on other machines and with other libraries, came out differently: about one coefficient of the centres in twenty, and those entries of the inverse that are nothing but rounding noise;
3. computes the keys and their bounds in exact whole numbers;
4. writes the texts (`program/texts.py`).

At all points of the torus the linear equations are solved in one order of the rows, the pivots of the centre.

`tubes.c` uses only the four operations of IEEE 754 doubles in a fixed order, no library and no fused multiply-add. So the result does not depend on the processor or on the compiler. It was compared for gcc 15 and for the clang that comes with Lean 4.35, without optimisation and with AVX2 and AVX-512: the same bits.

## What it needs

Python 3 without further packages (run with 3.13 and 3.14), and a C compiler: `$CC`, `cc`, `gcc`, `clang`, or the clang that comes with Lean, which needs no other headers. Lean's clang is found when `lean` stands in the search path; otherwise name it: `CC=<folder of Lean>/bin/clang bash make.sh ..`. `TUBES_LIB` can name a library compiled before:

    cc -O2 -ffp-contract=off -fPIC -shared -nostdlib -o tubes.so program/tubes.c

`make.sh` reads only this folder, no file from anywhere else is needed (`INPUTS.tsv`: none).

Time on one processor: about 3 seconds for a box of `NSF1L` (18 files, 121 tubes), 8 seconds for a box of `NSF1M` with 210 tubes (25 files). On average a box of `NSF1M` has 296 tubes and 28 files; the largest has 3,643 tubes and 296 files and takes minutes. While Lean compiles these files it reads nothing but the imported files and starts no program.

## neutral head

The closing file of every box of `NSF1M` (3,298 files) had a remark in the comment before `pieceS` that does not belong here. It is left out, the number of lines is the same; nothing else is changed. `NEUTRAL_SUMS.tsv` gives the SHA-256 of these texts. The other 119,022 files have the sums of the list of Lean sources.

All 122,320 files were written by this folder and compared with these sums: every one is the same.

## Files

* `make.sh`, `program/make.py`: find the box of a module and write its files
* `program/tubes.py`, `program/tubes.c`: the numbers of one tube
* `program/boxes.py`: reads the tables and makes the records of a box again
* `program/texts.py`: the Lean files of a box
* `data/charts.json`: the five systems; `data/index.tsv`: package, box, table, place, length, number of files; `data/boxes-*.xz`: the entries, each packed by itself (eight xz streams), so that one box can be read alone
* `samples/`: three texts
