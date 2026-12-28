# Sharper tubes over whole boxes

A file of this kind says: for every point of a box of three parameters there is exactly one solution in a small tube around a polynomial centre, and it lies in an even smaller inner tube. The boxes are those of finished tubes; these certificates have a centre of higher degree and therefore much smaller radii.

## What the program does

`bash make.sh MODULE OUT` writes one text, `bash make.sh all OUT LANES` writes all 8,020 and compares each with its SHA-256. `bash make.sh all - LANES` only compares and writes nothing.

1. `program/rows/` holds the equations of twelve charts, `data/tubes.tsv.zst` one line a tube: the exact box, a start value of the solution at the centre, and the SHA-256 of the text.
2. `program/certificate.py` finds the solution at 2,197 points of the box by Newton steps, fits the centre and the inverse of the Jacobian by polynomials and rounds the coefficients to multiples of 2^-64. This part is ordinary double precision and only proposes numbers.
3. `program/test.c` computes the test of the tube in integers, exactly as the Lean kernel does it later. The first of three settings that passes is used.
4. `program/write_tubes.py` prints the text from `program/text.template`.

874 tubes have one more entry in the table: smallest outer radii that are allowed, so that the tube before them lies inside.

## Versions, and when the text is the same byte for byte

Needed: Python 3 with numpy, gcc, zstd. The texts do not depend on the processor or on the version of numpy, and no setting is needed.

The files were first written with numpy and its BLAS on a processor with AVX-512, and their last digits follow it. The program repeats those steps on any processor. Every step that decides a last digit is written out in C in `program/digits.c`: the small systems of linear equations, the inverse, the values and derivatives of the equations, and the long products of the fits, which are added up in blocks of 256. The pseudo-inverses of the monomials at the nodes are matrices that do not depend on the box; they are read from `data/matrices.txt.zst` (hexadecimal), and `python3 program/certificate.py OUT` is how they were made.

All 8,020 texts were written anew from this folder and have the published sums: on an AMD processor (Zen 4) with the instructions of AVX-512 switched off in numpy and in its library, and on an Intel processor (Sapphire Rapids) as it is. The version of numpy was 2.5.3.

If a text is not the published one, the program says so (`not the published text`) and ends with code 3.

Time: a few seconds to compile the test and to read the tables, then less than half a second a tube; about 1 GB of memory for each lane.

## The further 323 tubes

For 322 tubes the start values were not kept, and for one the smallest allowed radii. They go out as texts: their names are in `texts.list`, about 126 KB packed each.

## What the program and Lean read

The program reads nothing outside of this folder. Lean reads nothing but the imported modules while it compiles such a file. The kernel needs about half a minute and 7 GB for one file.

## The head of the texts

The first comment of a text names the program that first wrote it. This program prints the same line.
