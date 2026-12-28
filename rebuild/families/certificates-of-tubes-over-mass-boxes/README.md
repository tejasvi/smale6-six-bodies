# Certificates of tubes over boxes of masses

10,277 Lean files. They stand in input 33, below the theorem of the module `D3ASM1.LastThmR23`; what they exclude and how they are joined stands in the folder `tubes-over-mass-boxes-and-their-exclusions`.

| names | files | certificates |
|---|---|---|
| `P1C3G` | 6,701 | 261,694 |
| `S0P648L` | 1,878 | 114,392 |
| `E1H7S2F` | 1,149 | 6,931 |
| `RK9BTR` | 384 | 9,275 |
| `GLUEFIN1BD`, `GLUEFIN1ZK` | 165 | 10,233 |

## What a file says

The equations are those of a central configuration of four bodies: ten complex unknowns, and three masses as parameters (the fourth is 1). A file holds some certificates, 1 to 71, each a list of whole numbers `cert` and one theorem `cert_ok : checkNK2 cert = true` (in the files that import only `NKDSharp.CheckV1`, `checkNK`), which the kernel computes. The numbers describe a tube, a neighbourhood of one solution over one box of masses: the exponents of the scaling (`G`, `E`), the box (`rhoC`, `xA`, `xB`), the solution in the centre (`ucR`, `ucI`), the polynomials of degree 6 that follow it over the box (`uPolys`), an approximate inverse of the derivative (`ys`), scale factors (`lam`), ten radii (`rd`) and bounds (`ell`). That the answer yes means exactly one solution in the tube over every mass of the box is a theorem about the test; it stands in other files.

## How the text is made

`bash make.sh MODULE OUT` writes `OUT/<path of the module>.lean`.

The polynomials and the inverse are nearly all of the digits, some 3,700 numbers a certificate, and they follow from little: the box, the exponents and the solution in the centre in double precision. `program/certificate.h` follows the solution from the centre to 343 points of the box, takes the coefficients by least squares, inverts the derivative at the same points and rounds; `program/print_texts.py` prints the text. The tables hold for every certificate the box, the exponents, the twenty doubles of the centre, radii and bounds. For 189,540 of the 401,191 certificates all other numbers come out as they are. For the others the old start value was not found again, and the tables also hold the differences between the saved and the computed coefficients, small whole numbers in units of 2^-64.

`data/`: 123 tables `book000.zst ..`, 752 MB in all (the texts take some 6 GB when packed, 20 GB plain), `index.tsv.zst` (module, table, first 16 digits of the SHA-256 of its text), `forms.json` (the words round the numbers). 178 small files, nearly all with certificates of degree 4, are not computed; they stand in `kept.zst` as they are.

## Does the same text come out?

All 10,277 texts were written by this program and compared with ours by SHA-256: every one is the same byte for byte.

The numbers are computed in double precision in a fixed order, so the last digits hang on the C library (`cos`, `pow`, `exp`, `log`, `log1p`, `atan2`): ours is glibc 2.41, and glibc 2.43 gave the same ones in the files that were tried. Modulus and logarithm of complex numbers do not come from the reader's library: they follow the GNU C Library step by step and stand in `program/complex_from_glibc.h` under its licence, LGPL-2.1-or-later. The program holds every text against the sum in the index; if a machine computes other digits, a line says so and the exit code is 3.

## Where the boxes come from

A search halved a box of masses until the test passed. That search is not part of this folder; its result, the boxes and the solutions, stands in the tables.

## Versions and time

gcc (any version that can keep `-ffp-contract=off`; clang too), glibc, zstd, Python 3.8 or later with its standard library. It needs a processor with fused multiply-add (all since about 2013). One to two seconds for one file; `python3 -I -B program/print_texts.py --all OUT LANES` writes all of them. Lean 4.35.0, Mathlib at commit 56a005855ea1. The files read nothing but the imported modules and start no program.
