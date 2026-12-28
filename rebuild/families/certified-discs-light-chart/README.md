# Certified discs in the light chart

A program and a table that write the 295,673 Lean files of the package `GCPL`, byte for byte. They stand below the closing file of input 3 (`CoreTopFinalV41`). The texts together have 101 GB; the table has 0.3 GB.

    bash make.sh GCPL.Q0_11_31_10 OUT          writes OUT/GCPL/Q0_11_31_10.lean

## What a file says

The region is cut into cells. A name `GCPL.Q<i>_<j>_<k>_<solution>` holds the three numbers of the cell (`m` in front of a number: minus) and the class of solutions; `_p<n>`, `_p<n>x<m>` and other endings name a part. In this chart the equations are a straight-line program in seven complex unknowns with three real parameters: the real and the imaginary part of `p`, and `nu = rho2 / rho3`. Where two solutions come close to each other, one certificate serves both: twelve unknowns, equations `progIV0` to `progIV4`.

For every box of the parameters a file holds one certificate `c0`, `c1`, .. in integers (units of 2^-64): centre and half widths of the box (`pc`, `h`), the unknowns at the centre (`x0`), an approximate inverse of the derivative there (`y0`), radii (`rR`, `rI`), rectangles (`B`), one test in integer arithmetic for the whole box, checked by the kernel (`ok`), and the statement: for all real parameters of the box there are complex numbers inside the rectangles that solve the equations (`tube`, `tubeN`).

## What the program does

All numbers of a certificate follow from the box, the equations and one approximate zero at the centre. The table keeps the box as it stands in the file and the zero cut to 16 binary digits. The program

1. finds the zero to 120 decimal places by Newton's method, and the inverse of the derivative there, and rounds both;
2. repeats the integer arithmetic of the Lean check and looks for radii that pass it: on the box before it was made wider by 2^17, 2^21 or 2^22 units on every side, or on the final box. As a rule one of these holds for all certificates of a file; files that hold certificates of several runs mix them;
3. prints the text in the form that the head of the file names. Four forms occur: the plain one; centre and inverse as packed integers (`Xd`, `Yd`); the converted one of `CVF1.LCB`, which leaves the start values out; and certificates of several files packed into one.

Each certificate is compared with a small checksum of its radii, each text with its SHA-256. A text with another sum is not written.

`python3 program/make_certificates.py --original . OUT MODULE ..` writes a converted file in the form from which it was converted. The programs of the package `E1FLK` read that form.

## The table

`data/certificates_00.tsv.zst` to `_63.tsv.zst`: one line a file, sorted into 64 parts by the cell. Six columns: name without `GCPL.`, SHA-256 of the text, form (`G` or converted `C`; `n` or `d` with or without `noncomputable`), head comment, imports, certificates. The certificates are separated by `;`, their ten fields by `|`: name, comment, centre, half widths, how the printed box differs from the stored one, start value (hexadecimal, `p` and a power of two), `short` or empty, degrees, equations, checksum of the radii. 7,215,139 certificates.

The boxes were searched: a program followed each known solution over its cell, tried the test on a box and halved the boxes that failed.

## Needs and time

Python 3.10 or newer and the program `zstd`. With the package `python-flint` it is about ten times faster (the same integers, only the large products are done there). Then, measured on a busy AMD processor (Zen 4), a certificate takes about 6 seconds of processor time, one of two solutions that come close to each other about 23; a file holds from one to some hundred certificates, 24 on average. So a usual file takes two to ten minutes on one core. Everything is integer arithmetic, apart from one step with IEEE doubles that is the same on every machine.

## The fast way

`program/fast_certificates.cpp` is the same program in C++ and needs no library: whole numbers of 128 bits, coefficient by coefficient, in place of long packed numbers. Between two rounds of the search for the radii only the error bounds change, so it computes the coefficients once.

    g++ -std=c++17 -O2 -ffp-contract=off -pthread -o fast_certificates program/fast_certificates.cpp
    ./fast_certificates . OUT GCPL.Q0_11_31_10          writes OUT/GCPL/Q0_11_31_10.lean (several names in one call are good)
    ./fast_certificates . OUT --all 38 16               every text of table part 38 with 16 threads: OUT/sums_38.tsv = name, SHA-256 of the text, `same` or `other`

It takes about .05 seconds for a certificate, .1 for one of two solutions; all 295,673 texts took about 200 processor hours on busy machines, with the program above it would be some 15,000. `--original` is there too. Compiler: gcc 11 or newer, 64 bits.

## 402 texts that are kept

402 files of an early edition of the search (form `Gd`, names mostly ending in `w<n>` or `u<n>_p<n>`) have radii that follow none of the rules above. Their texts lie in `data/saved_texts.tar.zst` (1.7 MB), and the program writes them from there.

## What was compared

Every one of the 295,673 texts was written again from this folder with `program/fast_certificates.cpp` and has the SHA-256 of the published list: 295,248 by one rule for the whole file, 23 by a rule for each certificate, 402 kept texts. With the Python program 192 whole files drawn by lot over the 16 forms were written, at least 4 of each: all have their SHA-256. Both programs compare every text that they write.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Whether every file was compiled with `-DElab.async=false` was not checked: the question mark in `MAP.tsv`.
