# Certificates of small tubes, written from box and zero

24,782 Lean files `BK<name>C.C<number>` and `BK<name>C.V<number>` with up to ten certificates each, together 140,453. A tube is the neighbourhood of one zero of the ten base equations over a small box of the three mass ratios. Its certificate holds the box, the zero at the centre of the box, a polynomial of degree 6 for the zero over the box, a linear approximation of the inverse Jacobi matrix, and radii, all as whole numbers. The library file `NKDSharp/SoundGV1.lean` says what it gives (`NKSound`): at every point of the box the equations have a solution whose real and imaginary parts differ from those of the polynomials by at most the radii `rd`, there is only one such solution, and its distances are at most the smaller radii `ell`. Lean computes one test over these numbers (`cert_ok : checkNK cert = true` in the files `C..`, `checkNK2 cert = true` in the files `V..`).

As texts the files have 6.3 GB, 1.5 GB packed. The long part of a certificate, the curve and the inverse matrix, is a function of its box and its zero; so the tables here (250 MB) hold only box, zero, powers and radii, and small differences where the zero is not known to its last digits, and `program/certificate.c` computes the rest. It is the program of the folder `tube-certificates-from-box-and-zero`, where the larger tubes come from.

## How it is called

    bash make.sh BKJ0110C.V003 OUT

writes `OUT/BKJ0110C/V003.lean`. It needs a C compiler, `python3` (standard library only) and `zstd`, and reads nothing from outside this folder. The first call for a table unpacks it and compiles the program into `OUT/.small-tube-certificates`; a file takes about a second.

* `program/certificate.c`: follows the zero from the centre of the box to 343 Chebyshev nodes, fits the polynomial of degree 6, inverts the Jacobi matrix at the nodes and fits it linearly, rounds everything to whole numbers.
* `program/write_lean.py`: packs the lists into one natural number each and writes the text.
* `data/files.tsv`: for every file the edition of the text, the table of its records, the number of its first record and of its certificates.
* `data/t<nn>.zst`: the records. `certificate.c` says what stands in a record, `records_of` in `write_lean.py` how they are written.
* `data/t<nn>.fix.zst`: for 70,087 certificates the zero is known only up to its last digits, because the text holds it divided by powers of the centre of the box, or because the start of its search is lost. For them the small differences between the published and the computed numbers are kept; `write_lean.py` adds them.

## Where the tables come from

A program cut larger tubes into smaller ones, followed the zero to the centre of the smaller box, and took radii with which the exact test passes. The tables were read out of the published texts, and for every certificate the program was asked whether its zero gives the published numbers. The search itself does not have to be repeated: Lean checks each certificate.

## What the last digits hang on

The numbers are the result of floating-point arithmetic, and the last digits belong to the text. They come out the same when the compiler does not join operations (`-ffp-contract=off`, set by the program) and `exp`, `log`, `pow`, `sin`, `cos`, `atan2`, `log1p` are those of the GNU C library (2.36 or later) on a processor with fused multiply-add (FMA; nearly every x86-64 processor since 2015). At every call the program tests the functions of the system at 4,000 points. When they give other digits, it writes nothing, says so and ends with code 3, because Lean refuses many certificates with other last digits. Debian 13 on such a processor, also in a container, gives the right digits. The folder `tube-certificates-from-box-and-zero` says which systems were compared.

## What was compared

All 24,782 files were written again with nothing but this folder in a clean Debian 13 (gcc 14.2, C library 2.41, python 3.13.5) on an Intel processor. Every one has the published SHA-256.

## Compiling

`lean --threads=1 -DElab.async=false --tstack=1048576`. Lean reads no other files and starts no programs. A certificate takes about ten seconds.
