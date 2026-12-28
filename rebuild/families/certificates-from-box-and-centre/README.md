# Certificates computed from a box of masses and the solution in its centre

42,348 Lean files of the packages `FarCov` and `EBC3RF` (names `..C0000`, `..C0001`, ..), 949,705 certificates. The program writes every one of them again byte for byte out of 1.4 GB of tables; the texts themselves are 54 GB plain and about 23 GB packed.

## What a certificate says

The masses are m0 = 1 and m1, m2, m3; the ten unknowns are the four numbers d0, .., d3 and the six numbers R_ij of the ten equations for central configurations. A certificate belongs to one box of masses. The box is a product of intervals in a chart, m_k = rho_k x1^a x2^b x3^c with whole numbers a, b, c (`G`, `rhoC`; middle `xA` and half width `xB`, in units of 2^-64). It gives a tube round one solution: ten polynomials of degree 6 in the three variables of the box (`uPolys`, with the constants `ucR`, `ucI` and the powers `E`), polynomials of degree 1 or 2 for the inverse of the Jacobian (`ys`), four scale factors (`lam`) and radii (`rd`, `ell`). The theorem `cert_ok` says that the test (`checkNK`, `checkNK2` or `checkNK3`) answers yes; the kernel of Lean evaluates it in whole-number arithmetic (`decide +kernel`, in some files by way of a faster test that the library proves equal). From it follows by the general theorem of the library (`NKSound`): for every point of the box there is exactly one zero of the ten equations, written in the scaled unknowns, whose real and imaginary parts differ from the values of the ten polynomials by at most `rd`; and it lies even within the smaller `ell`.

## How the program finds the numbers again

`program/certificate.h` takes the box and the solution in its centre (ten complex numbers in double precision), follows the solution to the 343 points of a 7 x 7 x 7 Chebyshev grid by Newton steps, fits the polynomials by least squares, inverts the Jacobian at the 343 points and fits these inverses too. All this is done in double precision, and the last digits of a certificate depend on every operation; so the program repeats them in the order in which the search did them, and its results are rounded to units of 2^-64 and 2^-32 as there.

The solution in the centre stands in the tables with all its digits. For 524,648 certificates the numbers come out as they stand in the text. For the other 425,057 the last digits of the centre were not determined: the constants in the text fix them only up to neighbouring values, which are too many to be tried where several constants are small, or the certificate came from a second program that did the same steps in another order. There the tables hold the differences of the 1680 coefficients in units of 2^-64, most of them numbers of three to five digits.

`program/print_texts.py` reads the tables, starts the compiled `program/numbers.c`, adds the differences, packs the coefficients into the long whole numbers of the text and writes the frame of the file.

    bash make.sh MODULE OUT                                 one file
    python3 -I -B program/print_texts.py --all OUT LANES    all files
    python3 -I -B program/print_texts.py --sums LANES       only the SHA-256 of every text
    python3 -I -B program/print_texts.py --list             the names

## The tables

`data/index.tsv.zst`: for every file the number of its table. `data/forms.json`: the openings of the files and the frames of a certificate (theorem with the test, order of the fields). `data/book000.zst`, ..: the tables. Each one begins with a line of JSON (number of certificates, the columns and their lengths in bytes); then the columns follow one behind the other, numbers as hexadecimal digits. In a column the lowest bytes of all its numbers come first, then the next bytes, and so on; within such a layer the first number of all certificates, then the second. The columns: `files` (name, opening, G, rho, nodes of the tree with their frame, first certificate, and the name of the tree where it is not the path of the file), `box` (lower and upper ends), `E`, `kP`, `way` (which of the ways of following the solution, 0 to 3), `degY`, `zero` (unknowns that are zero), `y` (the solution in the centre), `rd`, `ell`, `which` and `corrections` (the certificates with differences, and these), `few` (single further differences).

The radii `rd` and `ell` are stored, not computed: the search enlarged them until the exact test held, and that costs some hundred times more than all the rest.

## Where the boxes come from

A search in floating point cut boxes into halves until the test held on every part. It is not needed here and not in the release: another search gives other boxes and proves the same statements.

## Versions and time

Compiled with gcc 15.2.0; Python 3.14 or 3.13, `zstd`. `make.sh` compiles `numbers.c` once, into the folder `program`, so the folder has to be writable. The option `-ffp-contract=off` belongs to it, and a processor with fused multiply-add. The results were the same on AMD and Intel processors, with the C library glibc 2.41 (Debian 13) and glibc 2.43 (Ubuntu), with Python 3.13 and 3.14; the modulus, the logarithm and the quotient of complex numbers are written out in the program, since libraries differ in them. Modulus and logarithm follow the GNU C Library step by step; they stand in a file of their own, `program/complex_from_glibc.h`, under the licence of that library (LGPL-2.1-or-later), with its copyright lines, the sources and what was changed. One file takes about half a second, most of it for unpacking its table; all files together take about ten processor hours on a busy machine.

Lean reads no other file while it compiles these texts, only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. Options: `--threads=1 -DElab.async=false`.

## What was compared

All 42,348 files were written again by this program, and every one has the SHA-256 of the published list of the Lean texts.

The heads of the texts name the program and the makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What is not here

The files of the two packages that use these certificates (exclusions, trees and joins) stand as texts in the folder `followed-solutions-far-region-as-texts`. This program reads nothing from outside its folder.
