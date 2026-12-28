# Tight records, made again out of the boxes of their parents

18,528 Lean files of input 3: the packages `MPBR.Prod` (9,522 files), `E1C.Prod` (4,381), `MPBRL1.Prod` (3,302) and `W6own1.Prod` (1,323): 14.9 GB of text out of 82 MB of tables.

## What the files say

A certificate `c` has a rectangle of two parameters `s`, `d`; two mass ratios are `s - d` and `s + d`. For every point of the rectangle it has a region of six complex unknowns. `CertOK0R c`: at every point of the rectangle the equations have a solution in this region, and no second one. A record `r` has a smaller rectangle and a narrower region: a polynomial of degree 2 in the two parameters for each unknown, and a radius for each real and each imaginary part. `TightOKR c r`: at every point that lies in both rectangles, each solution in the region of `c` lies in the region of `r`.

A file has one or more certificates (`Ps`, the parents, 51 at most) and up to 256 records (`Ds`), packed into long naturals. The kernel checks the records one by one (`recOKR2`, `recOKRW` and similar names, `= true`, by `decide +kernel`): a Krawczyk test with an approximate inverse of the derivative matrix. Then there is one theorem for each parent, about every certificate `c` with the box data of this parent and with `CertOK0R c`: either `tight<p>`, each point of the rectangle lies in the rectangle of a record that is tight for `c`; or `tlist<p>`, every record of the parent is tight for `c`. Files of the packages `MPBR`, `MPBRL1`, `W6own1` and `E1C` join these records to the certificates that other packages deliver, or test the records themselves.

## What is stored and what is made

Stored for each file, one line in `data/files-NN.xz`: the parents (53 whole numbers each, box, centre, slopes, radii), for each record its tile in the parent's rectangle (a few digits 0 to 3, or row and column of a grid) and its twelve radii, the widths of the packed fields, the kind of the kernel test, and the names in the comment at the top.

Made by the program: the rectangle of each record, its 504 numbers besides rectangle and radii, the packed naturals, the cover trees and every short line. For a record these are

* the solution of the six equations in the middle of its rectangle and the polynomial of degree 2 (72 numbers): Newton steps in whole numbers with 256 binary places, rounded to multiples of 2^-80;
* an approximate inverse of the derivative matrix there (144 numbers) and its change with `s` and `d` (288 numbers). They were made in double precision with numpy, so their last digits hang on the order of the operations, and this order is one on processors with AVX-512 and another on those without. `program/small_matrices.py` has both step by step, for the inverse and for the products of matrices; the stored line of a file says which one was used. `program/equations.py` has the derivatives with their terms in the old order.

So the program needs no numpy. One thing asks for a processor with AVX2 and fused multiplication (most since about 2013): the powers of the two mass ratios (`rho2 ** 2`, `rho3 ** 3`, ... in `program/equations.py`) are those of the C library, and without these instructions some of them have another last digit. Then about three files of ten come out with another sum (118 of 401 drawn by lot from all four packages), and `make.sh` says so: `OTHER BYTES`, exit code 1. The first lines of `program/record_numbers.py` say "on every processor"; that holds for the steps with the matrices, not for these powers. The radii come out of a long search (up to 40 rounds a record); they are stored, not searched again.

## Use

    bash make.sh MODULE OUT                  one text, at OUT/<path>.lean, held against its SHA-256
    bash make.sh all OUT LANES PATTERN       every text whose name fits the regular expression
    bash make.sh check LANES                 all of them in memory, only compared
    python3 program/make_text.py names data  all modules with their SHA-256

Python 3.9 or newer, standard library only. A file takes about one second; with Python before 3.13, which has no fused multiply-add, two or three times as long. Nothing is read from outside (`INPUTS.tsv`: none).

## What was compared

Every one of the 18,528 texts was written from `data/` by this program, and its SHA-256 was held against the list of Lean sources: all are right. 60 of them, drawn from all four packages, were also made on a bare Debian 13 with Python 3.13.5 on a processor of another maker: the same bytes. On a Debian 13 with the C library told to take its way for processors without AVX2 and fused multiplication (`GLIBC_TUNABLES=glibc.cpu.hwcaps=-FMA,-FMA4,-AVX2,-AVX512F,-AVX`), 118 of 401 texts drawn by lot had another sum; with the C library as it is, all were right.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles these texts. The first comment of a text names the program that wrote it and two files of numbers of that time; these names mean nothing outside.
