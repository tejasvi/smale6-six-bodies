# Certificates by Taylor forms, masses up to 362

This folder writes all 8,999 Lean files of the package `CN2T` again: 8,912 files of certificates and 87 joints. Some 17 GB of texts come out of 1.35 MB of data. They are used in input 33, below the last theorem `D3ASM1.LastThmR23`.

## What the files say

* `CN2T.L.<part>_<number>`: up to eight certificates in a file, each for a small box of masses (three intervals, their ends in units of 2^-40). The lists `P` and `Q` hold long whole numbers; the kernel of Lean computes the test `okH` on them (`by decide +kernel`), and the answer is yes.
* `CN2T.C.<part>_<number>`: joints. They put the certificates of a group of boxes together, one statement for each group: `CUO a b (box) O`, for all positive masses in the box that lie outside of the small boxes of the list `O` the census `P1CN.B4.ClassCensus` of the class (a, b) holds. The classes are `1 om`, `om 1`, `om om` and `om (om ^ 2)`. The list `O` is empty in 1,413 of the 1,760 statements.

The boxes run from 1 to 98.8 in the first mass, from 1.41 to 362 in the second and from 2.59 to 362.1 in the third.

## How to call it

    bash make.sh CN2T.L.M16_0218 OUT      one file, some seconds
    bash make.sh ALL OUT 64               all files, 64 processes: 6.6 processor hours, some 80 MB of memory for each process
    bash make.sh CHECK 64                 the same, but nothing is written, only the sums are compared

One file is written alone; files of the same part are not needed. Needed: Python with numpy and mpmath, and zstd. `PYTHON` names another Python. At the end the program compares the sum of every text with `data/sums.tsv.zst`. If one has other digits, it says so and ends with code 3.

## How a file is made

A certificate belongs to a class and a box. `program/engine/gen_lean_v17.py` finds the solutions in the middle of the box, their Taylor polynomials of degree 4 in the three masses and the radii. A class has 15 solutions (14 for `om (om ^ 2)`): a solution that stands alone gets a record in `P`, two that stand close together get one common record in `Q`. `program/certificates.py` puts every record into one whole number, finds for some tests a direction in the plane (two further whole numbers) and writes the text round them. These programs are the same as in the folder `certificates-by-taylor-forms-one-light-body`; only the frame of the text differs (`okH false` in place of `okH true`).

Nothing of this has to be believed: Lean tests the numbers exactly.

## Data

* `data/boxes.tsv.zst`: 71,184 certificates: file, name, class, two cut degrees, the ends of the three intervals. The boxes were found by a search that is not in this folder; from the boxes on everything is computed anew.
* `data/parts.tsv`: for each of the 37 parts the two settings of the numeric library under which its files were written.
* `data/joints.tar.zst`: the 87 joints as they are.
* `data/sums.tsv.zst`: the first 16 digits of the SHA-256 of every text.

## Same bytes

All 8,999 files were written again with this folder and held against the published list of SHA-256 sums: every one is the same. 160 of them, drawn by lot with at least one of each part, were also written on a plain Debian 13 (Python 3.13.5, numpy 2.5.3, C library 2.41), all with the published sum. If one end of a box is moved by one unit, the file has other digits and the program says so.

THE PROCESSOR MATTERS. The numbers of a certificate come out of a floating point computation and hang in their last digits on the kernel of the matrix library and on its block sizes, and the files were written on several kinds of processors. The program sets both (`OPENBLAS_CORETYPE`, `OPENBLAS_L2_SIZE`), so that one machine gives the bytes of all of them:

* 8 parts: `SkylakeX` and `1024`, as on AMD processors with AVX-512
* 23 parts: `SkylakeX` and `2048`, as on Intel processors with AVX-512
* 6 parts: `Haswell` and `512`, as on processors without AVX-512

Take an AMD processor with AVX-512 (Zen 4 or Zen 5) for that; on an Intel processor the settings do not imitate the others. On a processor without AVX-512 the program writes the files of the first two kinds with the third setting, says so and ends with code 3: the last digits differ then, and Lean accepts the files all the same (3 of 3 tried; the files above, 3 of 3, hold with them). Versions of the whole run: Python 3.14.4, numpy 2.5.3 with its own OpenBLAS 0.3.34.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules. Lean 4.35.0, Mathlib at commit 56a005855ea1.
