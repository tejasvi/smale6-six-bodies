# Collision tubes of the inner part

This folder writes 1,963 Lean files, 1.6 GB of text, from 3 MB: all modules whose names begin with `R0Coll.`. They are used in input 3 (`RCSA1.Slice.FillLV16`).

## What such a file says

The chart describes two bodies that meet when the third parameter goes to 0. It is a system of six polynomial equations in six complex unknowns and three real parameters. A tube belongs to a box of the three parameters. It consists of a polynomial in the parameters for each unknown and of radii for its real and its imaginary part. A file holds about ten tubes. For each of them the kernel computes a test on the numbers of the file, and two theorems follow:

* `tube`: for all parameters in the box the equations have one zero, and only one, whose real and imaginary parts are closer to the polynomials than the radii.
* `loc`: every such zero is even closer; the smaller radii stand in the file as well.

Names: `R0Coll.C25mix1_07` is file 7 for cell 25 and the sign class `mix1` (the others are `mx2` and `mix3`). `pa`, `pb` and `x` before the number are later lists with smaller boxes. The tubes of the same kind in the outer part stand in the folder `finished-tubes-of-the-outer-part`.

## What the program does

`bash make.sh MODULE OUT` writes one text, `bash make.sh all OUT LANES` writes all of them and compares each with its SHA-256. `bash make.sh all - LANES` only compares and writes nothing.

1. `program/rows/` holds the equations of the three charts. `data/tubes.tsv.zst` has one line for each of the 18,958 tubes: the exact box and a start value of the zero at its centre. `data/modules.tsv.zst` has one line a file, with the SHA-256 of the text.
2. `program/certificate.py` finds the zero at 729 or 1,331 points of the box by Newton steps, fits the polynomials and the inverse of the Jacobian by least squares and rounds the coefficients to multiples of 2^-64. This part is ordinary double precision and only proposes numbers.
3. `program/test.c` computes the test of the tube in integers, exactly as the Lean kernel does it later, and finds radii that pass.
4. `program/write_tubes.py` prints the text from two templates.

How the boxes were found is not part of this folder.

## Versions, and when the text is the same byte for byte

Needed: Python 3 with numpy, gcc, zstd. The texts come out byte for byte on every processor and with every version of numpy, and no setting is needed.

The files were first written with numpy and its BLAS on an AMD processor with AVX-512, and their last digits follow it. The program repeats those steps on any processor. Every step that decides a last digit is written out in C in `program/digits.c`: the small systems of linear equations, the inverse, the values and derivatives of the equations, and the long products of the fits, which are added up in blocks of 256. The pseudo-inverses of the monomials at the nodes are matrices that do not depend on the box; they are read from `data/matrices.txt.zst` (hexadecimal), and `make_tables` in `program/certificate.py` is how they were made.

All 1,963 texts were written anew from this folder and have the published sums: on an AMD processor (Zen 4) with the instructions of AVX-512 switched off in numpy and in its library, and on an Intel processor (Sapphire Rapids) as it is. The versions of numpy were 2.5.3 and, for a sample, 2.5.4.

If a text is not the published one, the program says so (`not the published text`) and ends with code 3.

Time: a few seconds to compile the test and to read the tables, then a quarter of a second a file; about 1 GB of memory for each lane.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file.

## The head of the texts

The first comments of a text name the programs that first wrote it. This program prints the same lines. A file with a single tube has four more lines at its end that print the axioms of the theorem again.
