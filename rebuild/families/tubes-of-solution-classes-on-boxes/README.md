# Tubes of solution classes on boxes

7,309 records, two files each: `PTMCore1.N3PDL.Box.L<record>` holds the numbers and the tests of the kernel, `PTMCore1.N3PDL.Box.B<record>` draws the conclusions. A record is a box in three parameters (tau, A, Tau) with a tube around the root U = (U2, U3) of two equations and, for four classes of solutions, a tube around a root of five more equations in which U stands as two further parameters. The folder `tubes-of-solution-classes-on-slabs` does the same for another set of boxes, with the same program and other equations.

    bash make.sh MODULE OUT                                 the two files of one record
    python3 -B program/records.py -l NAMES OUT PROCESSES    a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What the files say

In `L`, `box_ok` says that the box is one, `c0` that the test of the tube of U and `c1` to `c4` that the tests of the class tubes answer yes on the numbers of the record, computed by the kernel. In `B`, for every point P of the box with P 0 > 0 (and the labels P 3 = 1, P 4 = -1) and every class k:

- `hTex`: there is a zero of the equations with U in its tube and the class coordinates in theirs,
- `hTnz`: a solution whose coordinates lie in these tubes has x and y different from zero,
- `hkill`, `hdom`: the exclusion and the condition of the kind (`KP`, `dom` of `pdlQAT`) hold for all coordinates in the tubes,
- `hTdisj`: a solution in the tubes of one class is not in those of another, nor is its image under `negC`,
- `rectU80`, `rectX80`, `rectU`, `rectC`: the coordinates lie in rectangles that are computed from the tubes.

## What the program does

`data/records_<number>.xz` holds a line for every record (`data/index.tsv`: first record of each file):

1. the box: centre and half widths, as multiples of 2^-30 (after the sign = as multiples of 2^-60),
2. the scales of rows and columns of the class equations, as powers of 2,
3. the roots at the centre of the box, with four digits, and the radii of the tubes, as multiples of 2^-60,
4. which of the forms of `data/forms.txt` the two texts have,
5. for every coefficient the difference between the finished file and the number computed here, in units of the last place of that number (mostly below 100; rounding errors).

`program/tubes.cpp` follows the roots by Newton steps to the 16 x 16 x 16 points of the torus |z_1| = |z_2| = |z_3| = 1 around the centre of the box and takes the coefficients of the roots (degree at most 6) and of the inverse Jacobians along them (degree at most 2) as Fourier sums, in units of 2^-60. `data/systems.txt` holds the equations and their derivatives as lists of additions and multiplications. `program/records.py` adds the differences, packs every polynomial into one hexadecimal integer and writes the two texts around the numbers.

The texts are the same byte for byte on every machine: `tubes.cpp` uses only + - * / on 64-bit numbers, each operation rounded by itself, in a fixed order, and no routine of a linear algebra library; the rest is whole numbers. The radii come from the search that found the certificates.

Every one of the 14,618 files was written once from these tables alone and held against the list of texts: all have the sum of the list. One record of every form (31) was written again under Debian 13 with its own compiler and python, and on an Intel processor by a program compiled without vector instructions: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 (3.9 or later, no other package) and a C++17 compiler for a 64-bit processor (`CXX`, default `g++`); the compiled program is kept in the folder for temporary files. About two seconds for one record; all records in an hour and a half of one processor.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. A file reads nothing while it is compiled and starts no program. `L` imports `PTMCore1.N3PDL.PdlKindsCoreV1` (the equations) and files of the library, `B` imports `L`, four files of `PTMCore1` and the library.
