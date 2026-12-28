# Near sides of the pair boxes

20,262 Lean files, 3.3 GB of text, out of 5 MB. They are used in input 3 (`SGL12.EdgeLeftV43`).

## What the files say

A *pair box* is a box of three parameters with a tube around a pair of zeros; the two zeros of the pair belong to the two square roots of one unknown of the tube. It has two sides, A and B, which differ by a sign in the positions. For 32 such sides the files state `RLF1.LeafCloseDXrG 0`: every end of a curve of solutions with 19 m0 <= m4 that is mixed, of the class of the tube and not of the sign class "Mono" (`GBCore.MonoAt`: D24 D01 = D14 D02 and D34 D01 = D14 D03; other theorems treat these ends) is closed if its gauge point lies on the side. This holds for both zeros of the pair and for every positive third parameter in the box.

| file | number | content |
|---|---|---|
| `KGNS.S3.<side>.M<n>`, `KGNS.S4.<side>.M<n>` | 20,084 | some small boxes of one side. The side is cut into a tree of boxes. For each small box the kernel computes tests on the numbers that stand in the file, and the boxes of the file are joined. |
| `KGNS.S3.<side>.Side`, `KGNS.S4.<side>.Side` | 32 | the files of one side joined: the statement for the whole side |
| `KGNS.T.C..` | 122 | the tubes of the pair boxes: polynomials in three parameters with radii |
| `KGNS.T.SF..` | 24 | tubes of the same form over strip boxes |

A name reads like this: `KGNS.S4.C1P4C000000A.M012` is class 1, pair 4, box 000000, side A, file 12. `S3` and `S4` are two versions of the writer that put fewer or more boxes into a file. 43 more names of the package `KGNS` belong to the library: 35 files with the theorems that the tests rest on, and eight tubes.

## Use

    bash make.sh KGNS.S4.C1P4C000000A.M012 OUT                              one file, two to five seconds
    python3 program/make_files.py OUT side S4.C1P4C000000A 8                all files of one side, with 8 processes

It needs Python 3.13 or newer with numpy, a C compiler (`cc`, or the one named in `CC`) and an x86-64 processor with AVX2 and fused multiply-add; without these instructions it says so and ends with code 3. The first call compiles the two C files in `program/steps`, so the folder has to be writable. A name that is not one of the 20,262 is refused.

## How it works

The search that cut the sides into boxes is not part of this folder; `data/trees` holds its result: for each small box its place in the tree and the names of the tests that settle it. The writer finds approximate solutions over the box in floating point, rounds them to whole numbers, and makes each test with the same whole-number arithmetic as the Lean checker before it writes the box. If a test fails, it stops. After that an exchange program puts faster forms of the same tests into the text; statements and numbers stay as they are.

- `program/make_files.py`: finds the side in `data/sides.tsv` and calls the programs in `program/parts`
- `program/parts/write3plain.py`, `write3.py`, `write3again.py`, `write4.py`: versions of the writer; the other folders hold what they read
- `program/parts/exchange`: the two exchange programs
- `data/certificates.json.xz`: the numbers of the tubes of the pair boxes
- `data/tubes.tar.xz`: the texts of the 146 tubes (`KGNS.T`); they are saved texts, the program only takes them out

## Same bytes

The rounded numbers begin in floating point. The files were first written with numpy on two kinds of processors, and their last digits follow the kind. `data/sides.tsv` names it for each side: `avx2` for 27 sides, `avx512` for five. The program repeats the steps of either kind on every processor, so no setting is needed:

- linear systems and products of matrices: `program/steps/fixed_linear_v5.c`, with the order of operations of OpenBLAS and numpy; the notice of both stands in the file
- square roots of complex numbers: `program/steps/same_digits.c`, which is laid before the C library with `LD_PRELOAD`, because versions of the library differ in them
- third powers of real numbers: the `pow` of the C library. For the five `avx512` sides `data/cubes.tsv.xz` says for each box which of them numpy's own routine rounded to the neighbouring number.
- the pseudo-inverse of the fit is the same matrix for all boxes: `program/parts/side/fit_avx2.txt` and `fit_avx512.txt`

This folder has written all 20,262 texts, and every one has the SHA-256 of the published list: with Python 3.13.5, numpy 2.5.5 and the C library of Debian 13 (glibc 2.41) on an AMD processor (Zen 4). 13 of the 32 sides came out the same on an Intel processor (Sapphire Rapids), and ten sides, among them the five marked `avx512`, with AVX-512 switched off in numpy; seven of these ten with Python 3.14.4, numpy 2.5.3 and glibc 2.43. The C files were compiled with gcc 15.2.0. In Python 3.14 `sum` adds complex numbers with a correction; the program does the same by itself, so that older versions give the same digits.

The head of each file names the program that wrote it first. These names have no other meaning; they stay because the published sums are taken over the whole text.

## What Lean reads while it compiles such a file

Only the imported modules. No data file.
