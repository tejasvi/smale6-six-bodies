# Certificates of one zero over a box of masses, seven families

4,139 Lean files with 129,512 certificates, of the families `E1H7L2` (1,108 files), `P1C3V3` (1,293), `GLUEFIN1RB` (516), `ET1RA` (456), `ET1RB` (390), `BECTR` (205) and `G6Z2B` (171). The program writes every one of them again byte for byte out of 0.3 GB of tables.

## What a certificate says

The masses are m0 = 1 and m1, m2, m3; the ten unknowns are the four numbers d0, .., d3 and the six numbers R_ij of the ten equations for central configurations. A certificate belongs to one box of masses. The box is a product of intervals in a chart, m_k = rho_k x1^a x2^b x3^c with whole numbers a, b, c (`G`, `rhoC`; middle `xA` and half width `xB`, in units of 2^-64). It gives a tube round one solution: ten polynomials of degree 6 in the three variables of the box (`uPolys`, with the constants `ucR`, `ucI` and the powers `E`), polynomials of degree 1 or 2 for the inverse of the Jacobian (`ys`), four scale factors (`lam`) and radii (`rd`, `ell`). The theorem `cert_ok` says that the test `checkNK` (`E1H7L2` and `GLUEFIN1RB`) or `checkNK2` (the other five families) answers yes; the kernel of Lean evaluates it in whole-number arithmetic (`decide +kernel`). From it follows by the general theorem of the library (`NKDSharp.SoundV1`, `NKDSharp.SoundV2`): for every point of the box there is exactly one zero of the ten equations, written in the scaled unknowns, whose real and imaginary parts differ from the values of the ten polynomials by at most `rd`; and it lies even within the smaller `ell`.

The other files of the same seven packages (kill tests on the tubes, trees and joins) read these certificates. They hold none themselves and go out as texts in other folders.

## How the program finds the numbers again

`program/certificate.h` takes the box and the solution in its centre (ten complex numbers in double precision), follows the solution to the 343 points of a 7 x 7 x 7 Chebyshev grid by Newton steps, fits the polynomials by least squares, inverts the Jacobian at the 343 points and fits these inverses too. All this is done in double precision, and the last digits of a certificate depend on every operation; so the program repeats them in the order in which the search did them, and its results are rounded to units of 2^-64 and 2^-32 as there.

The solution in the centre stands in the tables with all its digits. For 36,539 certificates the numbers come out as they stand in the text. For the other 92,973 the last digits of the centre were not determined: the constants in the text fix them only up to neighbouring values, which are too many to be tried where several constants are small. There the tables hold the differences of the 1680 coefficients in units of 2^-64, most of them numbers of three to six digits.

`program/print_texts.py` reads the tables, starts the compiled `program/numbers.c`, adds the differences, packs the coefficients into the long whole numbers of the text and puts them between the pieces of text that stand round the certificates.

    bash make.sh MODULE OUT                                 one file
    python3 -I -B program/print_texts.py --all OUT LANES    all files
    python3 -I -B program/print_texts.py --sums LANES       only the SHA-256 of every text
    python3 -I -B program/print_texts.py --list             the names

## The tables

`data/index.tsv.zst`: for every file the number of its table. `data/forms.json`: the openings of the files and the order of the fields of a certificate. `data/book000.zst`, ..: the tables. Each one begins with a line of JSON (number of certificates, the columns and their lengths in bytes); then the columns follow one behind the other, numbers as hexadecimal digits (a break in a line has no meaning). In a column the lowest bytes of all its numbers come first, then the next bytes, and so on; within such a layer the first number of all certificates, then the second. The columns: `files` (name; its opening; the charts G and rho of the file; for every certificate its name, the order of its fields and its chart; number of the first certificate), `frames` (empty here: all files have one of the openings of `forms.json`), `box` (lower and upper ends), `E`, `kP`, `way` (which of the ways of following the solution, 0 to 3), `degY`, `deg` (degree of the polynomials), `zero` (unknowns that are zero), `y` (the solution in the centre), `rd`, `ell`, `which` and `corrections` (the certificates with differences, and these), `few` (single further differences).

The radii `rd` and `ell` are stored, not computed: the search enlarged them until the exact test held, and that costs some hundred times more than all the rest.

## Where the boxes come from

A search in floating point cut boxes into halves until the test held on every part. It is not needed here and not in the release: another search gives other boxes and proves the same statements.

## Versions and time

`make.sh` compiles `numbers.c` once with gcc, into the folder `program`, so the folder has to be writable. The option `-ffp-contract=off` belongs to it, and a processor with fused multiply-add. Python 3.11 or later, `zstd`. The results were the same with the C library glibc 2.41 (Debian 13) and glibc 2.43 (Ubuntu), with Python 3.13 and 3.14. One file takes one to two seconds; all files together take about one and a half processor hours.

`program/complex_from_glibc.h` (the modulus and the logarithm of a complex number, step by step after the GNU C Library, since libraries differ in them) stands under the GNU Lesser General Public License, version 2.1 or later; its head says where the lines come from and what was changed.

Lean reads no other file while it compiles these texts, only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. Option: `-DElab.async=false`.

## What was compared

All 4,139 files were written again by this program from these tables, and every one has the SHA-256 of the published list of the Lean texts.

The heads of the texts name the program and the makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
