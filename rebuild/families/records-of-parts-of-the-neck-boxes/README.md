# Records of parts of the neck boxes, and of boxes of a second list

40,562 Lean files, some 87 GB of text, out of a program of 55 KB and a table of parts. No number of a file is stored: they are all computed anew.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have up to 120 solutions (x, y, h12, h13, h23). The folder `tube-records-of-the-neck-boxes` has the records of whole boxes: a tube around a root, a tube around each solution, and for each two tubes a number that says why they are disjoint.

Some solutions have no tube over a whole box. Then the box is cut in half in each direction, once, twice or more often, and the solutions that are still missing get their tubes over the parts. This folder has the records of such parts.

| names | number | content |
|---|---|---|
| `N3BChildB` | 13,944 | the records of the parts of one box |
| `NPCG2ChildB` | 5,641 | the same for the boxes of a second list (names `N3C12_..`, boxes `g<n>`) |
| `N3BOwnMB` | 10,379 | those records of parts that the cells of a box with a root of its own use; large ones are cut into files `q0`, `q1`, .. (444 files) with a file that imports them (43) |
| `NPCG2Recs` | 10,598 | the records of whole boxes of the second list |

A file has one record for each part (`k1_0_1_0` = the box is cut once, the part has the numbers 0, 1, 0). The root tube of a part is the root tube of the whole box carried over by the affine map; its radius grows by what the rounding to units of 2^-60 loses. The kernel computes the test `crecOK` of the module `N3BChildRecDefsV1` on the numbers of a record, and it answers yes (theorem `crec_ok`): every tube that the record holds around a solution passes the test of Krawczyk's method, and these tubes are pairwise distinct, one witness for each pair. The test does not say how many solutions there are; that all of them are met comes from other files. It is the test `recOK` of the module `D3PTMN3BRec_v1` without its part on the root tube; that this tube holds the root over the part, too, is shown in other files. For `NPCG2Recs` it is the whole test `recOK` (theorem `rec_ok`).

## Use

    bash make.sh N3BOwnMB.N3B_s31o128_r1_011.s31o128_r1_b45083 OUT

writes OUT/N3BOwnMB/N3B_s31o128_r1_011/s31o128_r1_b45083.lean. For many files: `bash make.sh list:FILE OUT` with one name a line. A tube takes about a quarter of a second on a free processor, and a file has 92 tubes on the average, at most 2,145 (36 files of `NPCG2Recs` have a root and no tube); to this come about 5 seconds for the start values of a box. It needs a C compiler, a processor with AVX2, and Python 3 with numpy, mpmath and python-flint. CC=... and PYTHON=... name others than gcc and python3.

## What is in the folder

- program/start_values.py: all solutions in the middle of a box, with 200 digits, from one polynomial in seven variables (data/polynomial.txt.xz) and a norm of degree 120
- program/newton.c: Newton steps for many points at once, plain double operations in a fixed order
- program/exact.py and exact.c: the test for a tube in whole numbers, the same integers as in the Lean check
- program/records.py: the equations, centres and inverses (discrete Fourier transform over 16 x 16 x 16 points), the witnesses. start_values.py, exact.py and exact.c are the same files as in `tube-records-of-the-neck-boxes`; newton.c and records.py give the same numbers as there in half the time
- program/children.py: the parts: start values carried from the middle of the box to the middle of the part, the root tube carried over exactly, the tubes of the wanted solutions, the text
- data/parts.tsv.xz: one line for each file: name; number of its heading; where the start values were found (`own` = in the middle of its box, `list` = in the middle of the first box of its list, then carried along); number of the root; corners of the box (sc rs A0 A1 Tau0 Tau1), `-` when the name gives them; the parts with the numbers of their solutions (`k1_0_0_0=60,70;..`; without a part's name: the whole box; without numbers: only the root); at the end the first 16 digits of the SHA-256 of the file
- data/lists.tsv: for each list of boxes the first one, sc A0 A1 Tau0 Tau1
- data/heads/: the headings of the files, with places for the name
- data/split.tsv: the 43 files that only import their parts
- samples/: three texts as make.sh writes them

The program needs nothing from outside this folder (INPUTS.tsv: none). It says itself whether a text equals the published one: the first 16 digits of every sum stand in the table; if one is different, make.sh ends with code 3.

## The names

`N3B_s31o128_r1_011.s31o128_r1_b45083` is slab 31/128, root 1, list 011, box 45083. The slab k/128 means s from (k - 1)/128 to (k + 1)/128. With 45083 - 40000 = 64 i + j the box is A from i/8 - 8 to (i + 1)/8 - 8 and Tau from j/4 to (j + 1)/4. The files with `N3_` or `N3C12_` belong to other slabs and have boxes of other sizes, listed in data/parts.tsv.xz. An ending `_fx1`, `_fx2`, `_r3fx1` or `_r3fx1b` marks a record that was made a second time, with the right one of two roots that lie close together; its heading has the number of that root, which need not be the one in the name.

## Versions and what repeats

The texts come out byte for byte with Python 3.13.5, numpy 2.5.5, mpmath 1.3.0 and python-flint 0.9.0. The last digits of the inverses depend on the matrix library of numpy. So make.sh asks for one fixed kernel of OpenBLAS (Haswell) and switches off the instructions of numpy beyond AVX2; every processor with AVX2 can do that.

Tested on December 27, 2026: make.sh of this folder wrote all 40,562 files, 15,830 of them on Intel processors and the others on AMD, and every one has the published SHA-256. Files of every kind came out the same with Python 3.14.4 and numpy 2.5.3. With one wrong solution number in the table make.sh ends with code 3.

## What Lean reads while it compiles such a file

Only the imported modules D3PTMN3BRec_v1, N3BComposeV1 and N3BChildRecDefsV1, and for the 43 files their parts. No data file.
