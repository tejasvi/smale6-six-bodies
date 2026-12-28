# Small boxes of tubes and cells, each out of one zero

This folder writes 186,970 Lean files of thirty-nine families, byte for byte. All of them are used in input 35.

## What the files say

The equations are seven polynomials in seven complex unknowns with two real parameters (x2, x3); they have several hundred zeros. A tube is a neighbourhood of one zero that moves along with it over a box of parameters. The box is cut into halves, in x2 or in x3, until a test holds on each small box; the kernel computes these tests, and the tests that neighbouring small boxes fit together.

* Tubes of two zeros together, an ordinary one and one of the explicit collinear or kite zeros: `HpH2TT`, `HpH2TS`, `HpH2TQ6`, `HpH2TCb`, `HpH2TR`, `CP2H7C07`, `H1bH1RF`, `H1bH1RK`, `H1bH1PC`, `H1bH1BU`, `HpG354TP`. A tube has files `D..` (small boxes), `L` (their list), `K..` and `S..` (parts of the tree), `Tree` and `Tube` (the theorem for the whole box).
* Cells: several trees over one box, one for each zero (or pair of mirror images) that is followed over it: `H1bH1P`, `HWBP`, `HpH1bBP`, `HpH1bF`, `HpH1bBF`, `H1bFQ2`, `H1bF1Clus`, `CP2H7`, `P1HG1F`, `P1HG1P`, `BCR3G`. Files `S..` hold small boxes, `F..` fold boxes (a tube about two zeros that meet in it), `T..` and `Q..` the trees.
* The same in other coordinates (a chart), where parts of a zero run to infinity: `DKWCT`, `E5XK`, `BcR003Y`, `K4A1H`; and small boxes written out as records: `HpZ1ZE`, `HpZ1ZS`, `MK9332`.
* Files that use them or stand beside them: `HE1Gen`, `C9331GE5`, `E5WPH`, `HpZ1E5C`, `HPCHs`, `HPCHw`, `H2bCov`, `HAMFSBB`, `MU1W1GTT`, `K4A1HE`.

`MAP.tsv` has a line for each kind of file, with its number and what it states.

## How to call it

```
bash make.sh HpH2TT.H0000.L OUT          # one file
bash make.sh --all OUT 16                # all files, 16 blocks side by side
bash make.sh --names                     # the names of all files
```

A file takes a few seconds, most of them for reading its block. All files together are some 130 GB; writing them took 13 hours of one processor.

It needs Python 3.13 or newer, no other package, and a processor that has a fused multiply-add (nearly all since 2013); it reads nothing outside this folder. (Older versions of Python 3 have no `math.fma`; with them the program gives the same files, but a small box takes 60 milliseconds in place of one.) We used Python 3.14.4 and 3.13.5 on Debian 13.

## The tables

`data/index.xz` says in which block a file stands. A block in `data/blocks/` is a ZIP archive of `.xz` parts:

* the texts, with a mark in the place of each small box (63,744 files hold no small box that could be made again and are kept whole);
* for each of the 10,812,241 small boxes: the box, the zero at its centre, two radii, seven scales where they are not simply the sizes of the zero, and the number of its test. For 9,666,104 of them the zero is found again from an earlier box of the same file (`program/root.py`: Newton steps, the last ones in whole numbers, so that the result does not depend on the machine), and the table keeps only what is left in units of 2^-80;
* a list of corrections: 32,410,330 numbers in 2,071,692 boxes, with what has to be added to them;
* for each of the 810,111 fold boxes all its 219 numbers.

A small box in a Lean text has 455 to 612 whole numbers. All but some thirty of them follow from the box and the zero: a polynomial of order 3 for the zero, an approximate inverse of the derivative that is linear in the box, and polynomials of order 2 for the explicit zero (by least squares on 25 points, `program/fit.py`). `program/leaf_*.py` compute them, one program for each kind of box: `leaf_cell.py` for cells, `leaf_pair.py` and `leaf_kite.py` for tubes beside a collinear or a kite zero, `leaf_swap.py` for the same in swapped coordinates, `leaf_chart.py` for the charts, `leaf_wall.py` for boxes of `HWBP` that were computed with many digits.

The zeros, radii and scales were found by a search (Newton steps from box to box; scales by the power method; radii by trial). The search is not needed here and is not part of this folder: Lean checks every small box again, and wrong numbers would be refused. The numbers of the fold boxes come from a fit whose starting points were not kept; so they stand in the tables as they are.

## The same bytes on every machine

Polynomials and inverse are computed in floating point. When the boxes were made, numpy did this, and there the last digits depend on the order in which its library for linear algebra multiplies and adds; that order is another one for each kind of processor. `program/steps.py` and `program/fit.py` write the order out in single operations of double precision (sums, products, quotients, `fma`), for the two kinds of inner loops that were in use: with AVX-512 (18,317 files) and without it (98,426 files). The table names the one for each file. So no library and no processor has a part in the digits.

For 198,800 boxes of `HWBP` double precision had not been enough, and their numbers were computed with many digits and then rounded. `program/leaf_wall.py` does the same in whole numbers; there every digit follows from the box, and no correction is needed.

Two things are left, and they are the corrections in the tables:

* a text keeps a zero only to 2^-80, small parts of it have lost last digits, and some numbers that follow from them differ;
* in 60,335 boxes the two zeros of a tube cross; 28 of their numbers come from a fit to zeros that were found point by point. The program fits them to the polynomial of the box in their place, and the table holds the difference.

With them **186,970 of 186,970 texts came out with the SHA-256 of our list** (3,025 of them with their old head put back, see below). We compared all of them on AMD processors, 70,034 with Python 3.13.5 and the others with 3.14.4, and 2,251 on an Intel processor.

## Neutral heads

In 3,025 files the head comment named a folder or a program of ours. Those words are taken out, the number of lines is the same, and the code is not touched. So these files have another SHA-256 than in the published list: `data/new_sums.tsv` gives for each of them the sum in that list and the sum of the text as it is written here. Put back into its old form each of them has the sum of the list.

## Compiling

The files import other modules of the library and of this folder. While Lean compiles them it reads only what they import and starts no other program. Lean 4.35.0.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 186,970 files 186,930 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
