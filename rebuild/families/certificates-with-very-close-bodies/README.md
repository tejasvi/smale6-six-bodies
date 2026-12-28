# Certificates with two or three bodies very close to each other

A program for the 12,842 Lean files `FarE6C1.B70.<name>_c<number>`: 99,888 certificates. As texts they are 6.6 GB, 2.6 GB packed; this folder has 36 MB. The other files of the package (`_k`, `G`, `KG2G` and so on) go out as texts in another folder.

    bash make.sh FarE6C1.B70.BC55Aa1p_c0 OUT
    bash make_many.sh NAMES OUT

`make.sh` reads nothing outside of this folder.

## What a certificate is

One mass is large, and a second one much larger still; in the solutions of these files one body `r` (`CloseRows.mk r [Q] 0`) is extremely close to the bodies in `Q`. In their chart the unknown d_j of such a body is replaced by 1 + d_r d_j, so nothing cancels. A certificate belongs to one box of the masses. The masses are written as constants times powers of x1, x2, x3 (`G`), the ten unknowns as constants times powers times functions near 1 (`E`), so the box may reach to the end where a ratio of masses is infinite. The certificate holds the constants, the intervals of x1, x2, x3 (`xA`, `xB`), the ten functions as polynomials of degree six (`uPolys`, packed into single numbers), an approximate inverse of the linear part as polynomials of degree one (`ys`), radii (`rd`, `ell`), and the ten rows of the equations with these constants worked out (`srows`).

`cert_ok` says that the test `checkS` on these whole numbers is true (`decide +kernel`). The files `_k` draw from it: over every mass of the box there is a zero of the ten equations in the tube, and only one.

## How the program works

`data/certificates/*.xz` holds for each certificate the box, the solution at its centre (doubles) and the radii; `data/trees.xz` what the certificates of one search tree share: chart, exponents, scales, number of bits. `program/certificates.py` leads the solution by Newton steps from the centre to 343 points of the box, fits the polynomials by least squares, inverts the linear part at 27 points, rounds, and works out the rows exactly in whole numbers. In 24 files one or more certificates came from a tile whose centre is not kept; these files stand as they are in `data/other_files.xz` (4 MB).

The boxes came from a search that halved a root box until the test passed; the radii were tuned with an exact copy of the test. Neither is needed here.

## The last digits

The polynomials show every digit of a double, so the last ones hang on the code that numpy and its matrix library choose for the processor. `data/trees.xz` names one of three settings for each tree (`program/settings.py`): `A` = the kernel SkylakeX of OpenBLAS, `B` = the kernel Haswell and numpy without AVX-512, `C` = SkylakeX with a second cache of 2 MB (Intel). `make.py` starts a process under the right one by itself; it needs a processor with AVX-512. The setting `A` (352 of the 653 trees; 5,063 of the 12,842 files hold a certificate of it) needs an AMD processor with a second cache of 1024 KB as well: OpenBLAS takes its block lengths from the second cache, and no switch sets them. On an Intel processor (Sapphire Rapids) files of the settings `B` and `C` came out with the published bytes (4 of 4 tried), files of `A` with other last digits (5 of 5). Where the processor cannot follow the setting of a file, the file comes out with other last digits, and `make.sh` says so (code 3). Lean accepts such files themselves (2 of 2 tried, written on an AMD processor without AVX-512), but the texts `FarE6C1.B70.*_k<n>` of closed-tubes-with-two-close-bodies-as-texts compare numbers with them and fit only the published bytes (2 of 2 failed over the other digits): for those texts write this folder where `make.sh` ends with code 0.

All 12,842 files were written by this folder, once under each Python named below, and their sums compared with those of the published texts: none is different, none is missing.

Used: Python 3.14.4, numpy 2.5.3 (with its own OpenBLAS), Linux, AMD processors with AVX-512. Also Python 3.13 with the C library 2.41, which rounds the logarithm of a complex number differently; the program therefore works it out itself. A certificate takes about .2 seconds, all files together some 7 processor hours.

## Compiling

Lean reads only the imported modules. Our files were compiled with `-j1 -DElab.async=false`.

The head comment of a file names the program that wrote it, as it did; so the sums are right.
