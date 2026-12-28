# Certificates for solutions over boxes, and the short records made of them

A program with its tables. It writes the 1,066,001 Lean files of the package `NPAMMF3F`, 41 GB of text out of 1.8 GB. They belong to the far part of input 25; all of them stand below the theorem `P3BHI1B.D3Final.V1`.

## What the files say

A region is cut into boxes in three real parameters `w`, `q`, `t`. On a box seven equations have several classes of solutions, with a number each. The equations are the chart `ChPFe`, a straight-line program with seven outputs. For a box and a class:

* `L<box>_<class>` holds the certificates, one for each of the 4, 8 or 16 parts of the `w` interval, as whole numbers in units of 2^-64: the box (`pcs`), seven centres that are polynomials of degree at most six in the place in the box (`cenSt`), an approximate inverse of the matrix of derivatives with entries of degree at most three (`ySt`), and radii (`radN`, `rinN`). The theorem `ok` is one test in whole numbers for the whole box at once, a Krawczyk test with parameters, evaluated by the kernel (`decide +kernel`).
* `L<box>_<class>H` says what the test means: at every point of the box there are complex numbers within these radii of the centres that solve the equations (`htube0`, `htube1`, ..).
* `RP<box>_<class>_<part>` is the same solution as a short record with centres of degree at most three. `cv` compares it with the certificate. `ts` holds its tests over the whole record, that is at every point of the box and for all values of the unknowns within the radii: three expressions of the chart are not zero, two expressions have positive real part (one out of the list of the chart, its number stands in the text, and the one that belongs to the disc of the box), and the seven unknowns stay in the rectangle `b`.
* `H<box>_<class>_<part>` states what follows for the solution (`ex`, `E`, `recG`, `rect`, `phPos`).
* `RP<box>_B<k>` and `H<box>_B<k>` are the same for several certificates in one file.

Where a class did not pass on a whole box, the box was cut into 4 or 16 pieces in `q` and `t`; their names end in `S2` or `S4` and two digits. Five files belong to all others: the chart (`ChPFe`, `ChPFeH`), its shorter form with the proof that both are the same (`ChPFeJ`, `ChPFeJ_ok`), and `RowsPFeH`: its rows are the rows that the other files of the proof use. They stand as texts in `data/kit`.

## What the program does

Nearly all bytes are the coefficients of centre and inverse. They were found once as the least-squares fit, in double precision, to the solution at 729 nodes of the box. `program/fit_numbers.cpp` computes this fit again from the box and a rounded solution. The first computation took another way through the same formulas, and its last digits depended on the processor; the tables hold the differences, some ten binary digits a number. `program/certificates.py` adds them and writes the file.

A short record follows from the certificate: its coefficients are those of degree at most three, divided by powers of the half widths and rounded, and its radius takes up all that was left out or rounded away. `program/short_records.py` does this in whole numbers and puts the texts of the three other kinds together.

* `data/cells-<nn>.xz`: rounded solutions, radii and differences of the 442,264 certificates, in blocks that are opened one by one; the form of a block stands at the head of `program/certificates.py`. `data/blocks.tsv` says where each block lies. The large files are named in `DATA.tsv` and have to lie in `data/`; the small `cells-00.xz` holds the samples.
* `data/files.tsv.xz`: a line for every file `L`, with the number of the expression of the list that is tested in each record and the place of the certificates. `data/groups.tsv`: the files with several records.
* `data/equations.txt`: the seven equations. `data/matrix_<a, b, c>.txt.xz`: the nodes and the matrices of the fit as three kinds of processors had computed them.
* `data/sums.tsv.xz`: the first eight digits of the SHA-256 of every text. The whole sums stand in the list of the Lean sources.

## Use

    bash make.sh NPAMMF3F.RPFpq2t16w1916_12_0 out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer, no other library) and a C++ compiler (g++ or clang++, or the one named in `CXX`) have to be there; `make.sh` compiles `program/fit_numbers.cpp` into a temporary folder. One file takes some three seconds, most of them for the compiler; all 1,066,001 took 20 minutes with 8 processes. This was done in a plain Debian 13 (Python 3.13, g++ 14.2, no other package), and every text was the published one.

Every text is held against its sum as it is written; if one differs, the program says its name and ends with 1.

## Same bytes on every machine

All floating point operations are plain ones of double precision in a fixed order, fused only where `fma` is written, so every processor gives the same whole numbers. Everything behind the fit is done in whole numbers. The run over all files was made on an Intel processor; 16,766 files drawn by lot were written on an AMD processor too, and 300 by a program compiled for plain x86-64 whose fused operations the C library did in software: the same bytes each time.

## Where the numbers come from

They were searched, not derived: a known solution was followed to the middle of the box, the fit was made there, and radii were tried until the test passed; where none did, the `w` interval was cut finer, then the box. The texts hold the numbers that passed, and nothing about the search enters the proof. A new search would give other last digits and prove the same statements.

## Compiling

Lean 4.35.0, `-DElab.async=false`. The files read nothing but their imported modules and start no program. A certificate took the kernel some two seconds. The heads name the program that printed a file and its lists of certificates; these short names have no other meaning.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,066,001 files 1,058,261 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
