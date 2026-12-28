# Tubes of solution classes on slabs

16,824 records, two files each: `PTMPdlS1.Box.L<record>` holds the numbers and the tests of the kernel, `PTMPdlS1.Box.B<record>` draws the conclusions. A record is a box in three parameters (s, A, Tau) with a tube around the root U = (U2, U3) of two equations and, for four or twelve classes of solutions, a tube around a root of five more equations in which U stands as two further parameters.

    bash make.sh MODULE OUT                                 the two files of one record
    python3 -B program/records.py -l NAMES OUT PROCESSES    a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

The name of a record is that of its box: slab, row and box; `_fx1s<n>` marks a part of a box that was divided.

## What the files say

In `L`, `box_ok` says that the box is one, `c0` that the test of the tube of U and `c1`, `c2`, .. that the tests of the class tubes answer yes on the numbers of the record, computed by the kernel. In `B`, for every point P of the box and every class k:

- `hTex`: there is a zero of the equations with U in its tube and the class coordinates in theirs,
- `hTnz`: a solution whose coordinates lie in these tubes has x and y different from zero,
- `hkill`, `hdom`: the exclusion and the condition of the kind (`KP`, `dom` of `NPCORE1.PSN3.pdlSN3_L`) hold for all coordinates in the tubes,
- `hTdisj`: a solution in the tubes of one class is not in those of another, nor is its image under `negC`,
- `hD`: the number `DSv` lies in the disc `dD k` for every U in the tube of U.

## What the program does

`data/records_<number>.xz` holds a line for every record (`data/index.tsv`: first record of each file):

1. the box: centre and half widths, as multiples of 2^-30,
2. the scales of rows and columns of the class equations, as powers of 2,
3. the roots at the centre of the box, with four digits, and the radii of the tubes, as multiples of 2^-60,
4. the numbers of the classes, the condition used, and three numbers a class for the disc in `B`,
5. for every coefficient the difference between the finished file and the number computed here, in units of the last place of that number (mostly below 100; rounding errors).

`program/tubes.cpp` follows the roots by Newton steps to the 16 x 16 x 16 points of the torus |z_1| = |z_2| = |z_3| = 1 around the centre of the box and takes the coefficients of the roots (degree at most 6) and of the inverse Jacobians along them (degree at most 2, in 17 records 6) as Fourier sums, in units of 2^-60. `data/systems.txt` holds the equations and their derivatives as lists of additions and multiplications. `program/records.py` adds the differences, packs every polynomial into one hexadecimal integer and writes the two texts around the numbers (`data/forms.txt`).

The texts are the same byte for byte on every machine: `tubes.cpp` uses only + - * / on 64-bit numbers, each operation rounded by itself, in a fixed order, and no routine of a linear algebra library; the rest is whole numbers. The radii come from the search that found the certificates.

Every one of the 33,648 files was written once from these tables alone and held against the list of texts: all have the sum of the list. One record of every form (40) was written again under Debian 13 with its own compiler and python, and on an Intel processor by a program compiled without vector instructions: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 (3.9 or later, no other package) and a C++17 compiler for a 64-bit processor (`CXX`, default `g++`); the compiled program is kept in the folder for temporary files. About two seconds for one record; all records in four processor hours, with a quarter of a gigabyte of memory a process.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. A file reads nothing while it is compiled and starts no program. `L` imports `PTMPdlS1.KindsCoreV1` (the equations) and files of the library, `B` imports `L`, `PTMPdlS1.SPrepV1` and the library.
