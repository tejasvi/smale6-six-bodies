# Kill checks of double solutions

42,656 Lean files `GKK.<group>.P<number>`, written byte for byte by `make.sh`, and 12,462 more of the same family that stand as parts inside the assembled files (`X12HC`, `X12HM`, `X12HR`). `make.sh` writes both kinds.

## What a file says

Two solutions of the equations of a boundary face can come together. A *pair certificate* describes such a double solution over a small box of three real parameters: eleven unknowns as polynomials of degree at most six in the parameters (`cN_X`, packed as integers at 2^-44), the box (`cN_pc`, `cN_h` at 2^-64), and 22 radii (`cN_rR`, `cN_rI`). That exactly one solution lies within the radii is proved elsewhere (families `GP3F`). A file here holds about 20 such certificates and for each one a check

    theorem kN : killF .. cN_pc cN_h cN_rR cN_rI cN_X cN_cp cN_tr = true := by decide +kernel

`killF` cuts the box into cells (the tree `cN_tr`). On each cell integer arithmetic shows for the double solution: the last mass is not real (leaves of kind 0 and 1), or, if it is real and positive, it is small: at most 0.2528 times the sum `F2HD.nSum` of the block (kind 2 and 3). The theorems behind it are `GKF.kill_GZ` to `GKF.kill_NZ2`, one for each form, in the library file `GKF.S1`: `killF .. = true` gives this condition (`HDP1.KL2.OK2`) at every point of the set that the certificate describes, and at its partner of the other sign.

## How a file is made

    bash make.sh GKK.qf1_325_1_1_0.P0 OUT

1. `data/<first part of the group>.tsv.zst` has one line a certificate: file, number, form, box, degrees, the root at the middle of the box rounded to 24 binary places (34 or all 44 where the solution is badly conditioned), and corrections.
2. `program/certmaker.cpp` makes the certificate again: Newton's method in doubles from the rounded root, root and inverse rounded to 2^-48, then exact integer arithmetic at 2^-64. A little more than half of the certificates come out equal at once. In the others some last digits hang on the double arithmetic with which they were searched; the corrections (place and difference) repair them. All numbers of all certificates were compared.
3. `program/killtree.cpp` searches the tree of cells and the polynomials of the three masses in doubles, with at most 64 cells (groups `c<n>_k<i>_<j>_g0`: 200; groups `rest_*`, the certificates for which 64 were too few: 256).
4. `program/print_kill.py` writes the text. `make.sh` holds it against the SHA-256 of our file (`data/sums.tsv.zst`) and ends with code 3 if it is another one.

`program/systems/<form>_lean.prog.txt` are the equations of the eight forms as straight-line programs with eleven outputs; the Lean kits hold the same programs.

What Lean reads while it compiles such a file: nothing but the imported modules `GKF.D2`, `FLW494.EncV2`, `MixTMKitLok160V1`.

## Versions, time, what repeats

g++ 9 or later (used: 15.2), Python 3.13 or later without packages, zstd. Both programs use only + - * / and square roots in double precision, in a fixed order, and whole numbers; every fused multiply-add is written out. So they give the same bytes with every compiler and on every processor; tried with -O0, -O2 and -O3, with and without FMA and AVX-512. A file takes one to a few seconds, nearly all of it for the certificates, all files together some 15 processor hours; compiling it with Lean takes about 1.5 seconds a certificate.

All 55,118 files (1,190,147 certificates) were made with these programs and tables, and every one has the SHA-256 of our file.

The certificates themselves were found by a search over whole blocks of parameters; that search is not needed to make these files and is not part of this folder.
