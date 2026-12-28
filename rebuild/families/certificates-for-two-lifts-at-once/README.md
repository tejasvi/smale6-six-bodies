# Certificates for two lifts at once, outer part

12,069 Lean files of the package `FAR` (`MAP.tsv`), all used in input 3: 11,994 certificates `FAR.C.<cell>M<n>`, which the program computes, and 75 small files, which lie here as they are.

## What a file says

In the outer part of the space of parameters the equations of the problem become a system of six equations in six complex unknowns, with polynomial coefficients in three real parameters. Where two solutions come close to
each other they are followed together: eleven equations in eleven unknowns. A file holds one **certificate** over one small box of the parameters and proves one statement, `c0_ok`: the test `checkPF` on the numbers of the
certificate gives `true`. Then for every point of the box the system has exactly one solution in a small neighbourhood of the given polynomial; this is proved once for all in the library.

A certificate consists of whole numbers only (64 binary places): centre and half widths of the box (`c0_pc`, `c0_h`), the approximate solution, a polynomial of degree 8 in the parameters for the real and the imaginary part of
every unknown, all coefficients packed into one number (`c0_Xn`), an approximate inverse of the derivative, polynomials of degree 4, packed in the same way (`c0_Yn`), the radii (`c0_rR`, `c0_rI`), and rectangles that contain the
values which later files compare (`c0_A2`, `c0_HC`).

The 75 small files are the equations of each kind of lifts as short programs with the algebra that ties them to the lifts (`FAR.K`, `FAR.P`, `FAR.P2`, `FAR.L2`) and six files with the statements by which certificates are put
together. 62 more files of `FAR` stand in the library.

## How to write a file

    bash make.sh FAR.C.B67c2MpPM42 OUT      one module
    bash make.sh @NAMES OUT                 all modules named in the file NAMES (one a line)
    bash make_many.sh NAMES OUT             the same on all processors

Needed: Python 3.8 or later without further packages, `zstd`, and a C++17 compiler with 128-bit integers (`g++`, or another one named in `CXX`). At the first call the search program is compiled into OUT/.build. Several calls may write into the same OUT at the same time. No network, no particular processor. A certificate takes about a fifth of a second, all files together less than one processor hour.

## What the program does

The program is the one of the folder `certificates-far-region` (`program/certificate.cpp` byte for byte); here it has a table of its own. A certificate is a function of its box and of the solution that is followed. So `data/`
holds for every certificate only the box, the kind of equations and a start value of seven digits for the solution. `program/certificate.cpp` finds the solution from there and computes the polynomials, the inverse and the radii
in whole-number arithmetic. `program/write.py` packs the numbers and writes the text. `program/systems/` has the equations as straight-line programs.

In 3,397 of the 11,994 certificates some coefficients of the solution or of the inverse differ in their last places from the ones in the proof, because the search had come to the solution from another starting point. These
differences stand in the table as corrections.

The floating point steps are written so that the result does not depend on the compiler or its options (`-ffp-contract=off`, no library type for complex numbers, `fma` only where it is written out).

## Data

`data/rows_<nn>.tsv.zst`, one line for each certificate, 64 parts by the first byte of the SHA-256 of the module's name modulo 64. Fields, separated by TAB: module; number of the head in `program/heads.json`; number of the
certificate and number of all certificates of its run (both stand in the head); then one field, itself divided by `|`: number in the file; name of the test; kind of equations, class and chart, leaf; degrees; box (six whole
numbers, 80 binary places); start value (real and imaginary part of every unknown); corrections `i:k:d` (coefficient k of polynomial i is changed by d in its last place). `data/kit.xz`: the 75 small files. There is no other
input (`INPUTS.tsv`: none). Lean reads no file and starts no program while it compiles such a module.

In one of the small files, `FAR.E0V1`, the words in brackets after the name went out of the stored comment; `data/new_sums.tsv` has the published sum and the sum of the text as it is written here.

## What was checked

Every one of the 12,069 texts was written by this folder and its SHA-256 held against the list of the Lean sources: 12,068 are the same, and `FAR.E0V1` is the one with the changed comment.

The stored comment at the head of a file names the program and the maker that wrote it first. These short names have no other meaning.
