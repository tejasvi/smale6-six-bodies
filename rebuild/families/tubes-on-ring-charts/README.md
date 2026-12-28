# Tubes on the ring and neck charts

22,087 files with up to eight records each. A record is a box in three parameters together with a tube around one root of a system of 19, 26 or 40 equations (two, three or five members, their symmetric functions as unknowns), the inverse of the Jacobian along the root, polynomials for the members, and a list of inequalities and key polynomials that hold on the tube.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/leaf.py -l NAMES OUT PROCESSES       a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

A name reads `K1RE1.<chart>.<E2 or E3><part of the chart>K<number of members>L<number>`. The charts whose name begins with N are those of the neck (3,478 files), all others those of the rings (18,609 files).

## What a file says

For the k-th record `b_k` says that the box is one (three positive half widths), `mc_k` and `mg_k` that the polynomials `PC_k`, `PG_k` are well formed, and `c_k` that the test (`tubeBTD` or `tubeBC`), computed by the kernel, answers yes on the numbers of the record. A theorem of the library (`PTMCore1.tubeBTD_sound_g` for the first form) concludes from it: at every point of the box, and for every function that stays within the radii `XR_k` of the polynomials `PG_k`, exactly one root of the equations lies in the tube, the inequalities of the record hold for every point of the tube, and the key functions stay within the stored models. The files of the same name with F and H in place of L use it, for the neck the files with A in place of L.

## What the program does

`data/<chart>.<part>.xz` holds a line for every file and one for every record:

1. the box: centre and half widths, as multiples of 2^-30,
2. the root at the centre of the box, with four digits, and the members, with four digits,
3. the radii of the tube and of the discs, as multiples of 2^-60, and the numbers of the inequalities,
4. the numbers of the coefficients whose last kept bit in the finished file differs from the one computed here, with the difference (on the average 2,600 of the 16,000 numbers of a record with two members, 1,900 of 29,000 with three, 14,500 of 67,000 with five; most of them belong to entries of the inverse that are zero in truth and hold only rounding errors).

`program/ring.cpp` follows the root by Newton steps to the 12 x 12 x 12 points of the torus |z_1| = |z_2| = |z_3| = 1 around the centre of the box and takes the coefficients of the root (degree at most 4, 52 leading bits), of the inverse Jacobian along it (degree at most 3, 32 leading bits) and of the members (degree at most 4) as Fourier sums. It adds the stored differences, computes the key polynomials with whole numbers from these numbers, and packs every polynomial into one hexadecimal integer. `data/systems.xz` holds the equations, their Jacobians and the key functions as lists of additions and multiplications. `program/leaf.py` writes the Lean text around the numbers.

The texts are the same byte for byte on every machine: the first part uses only + - * / on 64-bit numbers, each operation rounded by itself, in a fixed order, and no routine of a linear algebra library; the second part is whole numbers. The radii and the numbers of the inequalities come from the search that found the certificates.

Every one of the 22,087 files was written once from these tables alone and held against the list of texts: all have the sum of the list. One file of every form (98) was written again under Debian 13 with its own compiler and python, and on an Intel processor by a program compiled without vector instructions: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 (3.9 or later, no other package) and a C++17 compiler for a 64-bit processor (`CXX`, default `g++`); the compiled program is kept in the folder for temporary files. About five seconds for one file, half of it for reading the tables; all files in 14 processor hours, with a third of a gigabyte of memory a process.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. A file reads nothing while it is compiled and starts no program. It imports the equations of its chart (`K1RE1.<chart>.<part>Kinds`; the neck charts and some others take those of `NK1` and `RK5`), in some files a faster form of the test (`QXC1.CKK1...`), and files of the library.
