# Certificates of tubes, written from box and zero

51,985 Lean files of certificates, 735 packages `Q<cell><letters>`, together 4,808,640 certificates, and 11,288 small files of kills that belong to them. A certificate says: over one box of the three mass ratios (`m1`, `m2`, `m3` over `m0`) the ten base equations in ten complex unknowns (`Z10` in the Lean files) have one zero, and no second, in a tube around a given polynomial curve. It holds the box, the zero at the centre of the box, a polynomial of degree 6 for the zero over the box, a linear approximation of the inverse Jacobi matrix, and radii. Lean computes one test over these whole numbers (`cert_ok`). The files belong to input 33; the files above them join the tubes along the walls of the boxes and rule every tube out (its *kills*).

As texts the certificates have 224 GB; the tables of all their numbers have 125 GB packed. But the long part of a certificate, the curve and the inverse matrix, is a function of its box and its zero. So the tables here hold only box, zero, powers and radii, 277 bytes a certificate, and `program/certificate.c` computes the rest, digit for digit.

## How it is called

    bash make.sh Q210A.C003 OUT

writes `OUT/Q210A/C003.lean`. It needs a C compiler, `python3` (standard library only; compared: 3.13 and 3.14) and `zstd`, and reads nothing from outside this folder. The first call for a package unpacks its table and compiles the program into `OUT/.tube-certificates`; after that a file with 100 certificates takes one to four seconds, a file of kills twenty seconds on the average, the longest ten minutes. All files together take some 110 processor hours.

* `program/certificate.c`: follows the zero from the centre of the box to 343 Chebyshev nodes, fits the polynomial of degree 6, inverts the Jacobi matrix at the nodes and fits it linearly, rounds everything to whole numbers. Two ways to follow the zero (`kind` 0 and 1) stand for the two programs that searched the boxes.
* `program/write_lean.py`: packs the lists into one natural number each and writes the text. Edition 2 and 3 of the text differ in the proof term of `cert_ok`: the plain test or a faster one that implies it.
* `data/packages.tsv`: package, edition, table, number of certificates of version 1 (files `C...`) and 2 (files `V...`), certificates in one file.
* `data/<table>.zst`: the records (4,892,943 in all: some groups had a few files more than the proof uses). `certificate.c` says what stands in a record, `records_of` in `write_lean.py` how they are written: column by column, in bytes that are no letters or digits.
* `data/<table>.fix.zst`: for 8,524 certificates the zero is known only up to its last digits (the start of their search is lost). For them the small differences between the published and the computed numbers are kept; `write_lean.py` adds them.

## Where the tables come from

The boxes were searched: a program followed one zero over a cell of masses, tested each box with an exact copy of the Lean test, and halved it when the test failed. The tables hold the result, every box with its zero. The search itself does not have to be repeated: Lean checks each certificate.

## What the last digits hang on

The numbers are the result of floating-point arithmetic, and the last digits belong to the text. They come out the same when the compiler does not join operations (`-ffp-contract=off`, set by the program) and `exp`, `log`, `pow`, `sin`, `cos`, `atan2`, `log1p` are those of the GNU C library (2.36 or later) on a processor with fused multiply-add (FMA; nearly every x86-64 processor since 2015). The quotient of two complex numbers, their length and their logarithm differ between builds of the libraries, so the program has its own, written from published formulas. At every call it tests the functions of the system at 4,000 points. When they give other digits, it writes nothing, says so and ends with code 3: Lean refuses many certificates with other last digits. Four files were written without FMA to try it, and only one of them was accepted. Debian 13 on such a processor, also in a container, gives the right digits. (`OTHER_DIGITS=1` in the environment makes the program write all the same.)

Compared, always with the same bytes: C library 2.36 (Debian 12), 2.41 (Debian 13), 2.43 (Ubuntu 26.04) and 2.44; gcc 14.2, gcc 15.2 and clang 23; AMD (Zen 3, Zen 4, Zen 5) and Intel processors (Sapphire Rapids), also with the AVX-512 paths of the library switched off. Without FMA other digits come out, and with the older C library 2.31 (Debian 11) too.

## What was compared

All 51,985 files of certificates and all 11,288 files of kills were written again with nothing but this folder in a clean Debian 13 (gcc 14.2, C library 2.41, python 3.13.5), on Intel and AMD processors. Every one has the published SHA-256.

## Compiling

`lean --threads=1 -DElab.async=false --tstack=1048576`. Lean reads no other files and starts no programs. A certificate takes six to eight seconds in edition 3 and about ten in edition 2, a file with 100 of them ten to seventeen minutes.

## The kills

11,288 small files `Q<cell><letters>K.KC<number>` and `.KV<number>`: for single tubes the facts of the tube together with its kill T1 (`TubeKilled`: `T1P` holds at each of its points). `make.sh` writes them like the others. `data/kills.tsv` says which tubes of the certificate file stand in a file, and which of the two editions of the search made it. `program/kills/write_kills.py` computes their certificates and looks for the data of the kill, with whole numbers only.
