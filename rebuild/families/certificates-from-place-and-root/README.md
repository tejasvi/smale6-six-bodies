# certificates-from-place-and-root

Lean texts of 963,193 files of the packages C1T (certificates, 945,814 files) and C1L (the files that join them, 17,379), all used in input 3. Five of the joining files stand here as texts (texts/, texts.list); all others are written by the program.

## What the files say

The equations have eight or thirteen unknowns and three real parameters. A certificate belongs to a box of the parameters and to one solution at its centre. A file `C1T.<set>.M<n>` holds one or more certificates; for the certificate `r<number>` it has

- `_pc`, `_h`: centre and half widths of the box, whole numbers over 2^64
- `_Xd`, `_Yd`: the solution as polynomials of degree 6 over the box, and the inverse of the derivative as polynomials of degree 3
- `_rR`, `_rI`, `_B`: radii of the tube around these polynomials, and a rectangle for each unknown
- `_ok`: the test in whole numbers, evaluated by the kernel; `_tubeN`: for every point of the box there is a zero of the equations in the tube, it lies in the rectangles, and it is the only one in the tube
- then a tree of smaller boxes and one kernel test for each leaf (`_p0`, `_p1`, ..). Where a file has many leaves they stand in files of their own, `C1T.<set>.P<n>_<part>`.

A file `C1L.<set>.B<branch>_<n>` takes certificates of one branch, some of them out of other sets, and turns them into the records that the files above it join.

What the tests mean is proved in the library (packages P55L, Q12R, C2J and T11B2BF). 1,253 files `C1L.KLJ..` and 17 files of the sets K4T1a and K4T2a were written by other programs; they are in the folder joined-records-and-odd-files-as-texts.

## Use

    bash make.sh C1T.KZAx.M0 OUT        one file (and the parts P0_.. that belong to it, if there are any)
    bash make.sh C1T.KZAx OUT           all files of a set
    bash make.sh C1L.KZAx.Bm58_m1_7_10_0 OUT

Python 3 and the program zstd are needed. A C compiler, when there is one, makes the products of polynomials faster; without it the same numbers come out, a hundred times slower. The package mpmath 1.3.0 lies in program/newton (its licence beside it). The folder reads nothing from outside.

## How a text comes about

1. The record of the certificate gives the box, the solution at its centre as whole numbers over 2^64, the radii, the rectangles, and the tree of boxes with the numbers of each leaf.
2. The solution is found once more with 50 digits, and the inverse of the derivative there.
3. From there on whole numbers only: Newton steps on polynomials (program/newton, the same integer arithmetic as in the Lean files) give the polynomials of `_Xd` and `_Yd`, nine tenths of the packed text.
4. program/printer writes the text.

So every text is the same on every machine. (The printer takes one square root of a complex number in ordinary floating point. program/printer/c1emit/length.py and complex_functions.py give it the last digits of the first run everywhere; they follow the GNU C Library and CPython, each with its notice and its licence beside it.)

## Tables

- data/records-1-of-6.zip to records-6-of-6.zip (7.5 GB, DATA.tsv): 64 portions, one line a file; the set decides the portion (run.py, portion). The fields of a line: set, number, number of files of the set, version of the tests, leaves in a file of parts (0: no parts, 1: 25), certificates. The fields of a certificate: number, branch, order of two solutions swapped, single or pair, name of the equations, name and line of the search it came from, centre, half widths, three shifts of the packed numbers, radii (two lists), rectangles, kind of the leaves, leaves (place in the tree, kind, numbers)
- data/example-KZAx.jsonl.zst: the records of the set KZAx alone, so that the examples above run without the large tables
- data/joins.jsonl.zst: for each joining file the set, the branch, its number and version, the certificates with their files, the version in its first comment, and one more import line if there is one
- data/programs.json: the equations of each name as a list of steps
- data/heads.json: four sets whose first comment names the printer in another way than the others
- data/boxnames.txt: the boxes that have a file of their own in the library (Q12R.TB)

## What was compared

Every text was held against its published SHA-256 sum. What each part was written with:

- The 17,374 joining files: all of them by the functions of this edition, and once more by a second hand with this folder itself. All are the same.
- 655,636 certificate files: 653,451 of them by an earlier edition of program/run.py. The functions that compute the numbers and call the printer are unchanged since; the step that forms the text has got two additions, another first comment for four sets and another size of the parts for one. The files of these sets (B1, S2, G0, W1 here, 2,185 files) were written again with the additions, by `bash make.sh C1T.<set> OUT`. All are the same.
- 290,178 certificate files (229 sets): all of them by another hand with this folder itself. All are the same.

Before the long run one or two files of every set and every kind of leaves and equations were written (16,661 files); that is how the five sets with another form were found.

## Time

About 0.3 to 2 seconds a file on one processor, 250 processor hours for all.

The first comment of each file names the programs of its makers by their short names. It is stored in the compiled file and was left as it was.
