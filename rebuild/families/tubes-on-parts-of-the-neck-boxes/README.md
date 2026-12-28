# Tubes on parts of the neck boxes

79,699 Lean files, 85 GB of text, out of a program of 61 KB and 374 MB of data.

## What such a file says

A box is a range for three parameters (s, A, Tau). The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2 and m3 = (1 - m1)(1 - h)/2 with h = A m1. Two equations have four roots (u2, u3) there; over each root five more equations have up to 120 solutions. The folder tube-records-of-the-neck-boxes writes the files that hold one tube around each solution over a whole box and one root. Where such a tube is not found, or is too wide for a later test, the box is cut into parts, and the files here hold tubes over the parts: a centre (polynomials of degree 6 in the parameters), radii, an approximate inverse of the matrix of derivatives. The five equations stand in four charts (program/equations.py): h, x, v and d; the last three stay regular where a solution of the first runs away to large values.

The kernel computes tests on these numbers, and they answer yes:

- the part lies in its box, and its root tube is the root tube of the box carried to the part (`sub_ok`, `trans_ok`), or it has a root tube of its own (`root_ok`);
- every tube passes the tube test with its stored inverse and radii (`classOK`, `uclsKOK`, `pclsOK`);
- the tubes of one list are pairwise apart (`disjOK`), and apart from the tubes that other files hold over the same part (theorems `cross..`).

Files with other names put these lists together: for a region of a box they name at least 120 tubes that are pairwise apart, and for each of them the test that excludes it; `BoxRoot2Q` joins the regions of a box.

| package | files | what it holds |
|---|---|---|
| NPCRB1 | 15,217 | the boxes at the smallest m1 (s near 1.5/128, 3/128, 5/128, 7/128): RecsQ a whole box, ChildBQ and OwnHQ its parts, V4QP the chart v, Kill.. the tests that exclude a tube, the others the regions |
| N3BUKBP, N3BUKB, N3BUKBXP, N3BUKBX | 19,310 | parts of the boxes with s near 17/128 to 33/128 in the charts x and v; the files with P in their name hold the tubes, some other files too, most of them only join files |
| N3BMaskMergeP, N3BMaskMergeB, N3BMaskMergeXP | 13,557 | regions of these boxes put together; 183 files of N3BMaskMergeB belong to boxes with s near 11/128 and 13/128 |
| N3BPdlB, N3BPdlBP, N3BPdlBX, N3BPdlBXP, N3BPdlXA | 22,305 | parts of the boxes with s near 9/128 to 33/128 in the chart d, and the tests that their tubes lie apart from those of other files; some only join files |
| N3BOwnPD | 2,890 | the same for further parts of the boxes with s near 17/128 to 33/128, and for four boxes with s near 109/512 and 129/512 |
| N3BOwnMW | 3,368 | regions of these boxes closed, each out of the tubes of several files (pieceM) |
| N3BMergeB | 2,471 | regions of a box put together (s near 9/128 to 29/128) |
| N3BChildAB, N3BChildAXB, N3BChildBQ, N3BV4QP, N3BRecsQ | 581 | the same kinds for further boxes: s near 11/128 and 13/128 (N3BChildAB, N3BChildAXB), the others at the smallest m1 near A = -1 |

## Use

    bash make.sh N3BPdlB.N3B_s17o128_r3_009.s17o128_r3_b44438 OUT

writes OUT/N3BPdlB/N3B_s17o128_r3_009/s17o128_r3_b44438.lean. A tube takes .1 to .3 seconds on a free processor (1 to 2 seconds in some files OwnHQ with a finer grid), so most files take less than a minute, the longest (1,225 tubes with the finer grid) half an hour; files without tubes take a second. 300 MB of memory. It needs a C compiler, zstd and Python 3 without any package. CC=... and PYTHON=... name others than gcc and python3.

    python3 -B program/write_text.py LIBRARY OUT MODULE MODULE ...

writes several files; make.sh shows how the library is compiled. Every text is held against the first 8 digits of its SHA-256; one that came out otherwise would be named, and the program would end with code 3. The folder needs nothing from outside (INPUTS.tsv: none).

## How a file comes out

The text is stored without its long lists of numbers (data/frames). For each list there is one line (data/lists): which solution it belongs to, five radii, ten powers of two. The program computes the numbers of the list:

1. Start: the solution in the middle of the whole box (for most boxes with names N3_.. in the middle of the first box of their list), ten double numbers (data/starts.txt). It is the exact solution, rounded, for parameters that were rounded to double numbers before.
2. Newton steps from there to the middle of the part, 24 or 384 steps along the segment, in some files over the middle of the box.
3. From the middle of the part to the 16 x 16 x 16 points with |z| = 1 (32 x 32 x 32 with the finer grid): 33 steps outward, four Newton steps each.
4. A discrete Fourier transform gives the centres; the inverse matrices at the same points give the polynomials of the inverse (fit.c). All coefficients are rounded to multiples of 2^-60 and packed.
5. The root tube of the whole box is carried to the part in whole numbers.

The radii are stored, because their search in whole numbers would take most of the time; the tube test checks them anyway.

## What is in the folder

- program/equations.py: the equations in all charts, with their derivatives; tubes.py: steps 2 to 5; newton.c: Newton steps for many points at once; fit.c: Fourier transform, matrices of derivatives and their inverses; write_text.py: the files
- data/texts.tsv.zst: one line for a file; data/boxes.tsv.zst: 14,079 boxes and their start points; data/starts.txt.zst: 188,209 solutions; data/frames, data/lists. The heading of write_text.py says what the columns are
- samples/: three texts as make.sh writes them

## Versions and what repeats

All 79,699 files were written by this program and compared: every one is byte for byte the text that Lean compiled (AMD processors, Zen 4; Python 3.13.5; the C files compiled for AVX-512). 1,465 of them, drawn from the packages, were written once more on an Intel processor (Sapphire Rapids) and came out the same; so did 84, some of every line of MAP.tsv, with make.sh in a bare Debian 13 (gcc 14.2), and 41 texts of the packages NPCRB1, N3BUKBP and N3BPdlB with Python 3.14.4, with the C files compiled for AVX2, and for the plainest x86-64 with the instructions for fused steps switched off, where the program puts these steps together from single ones. The numeric part was compiled for a 64-bit ARM processor as well, with clang, and run under an emulator: 6 tubes, 8,040 numbers, all the same.

The numbers were found at first with numpy 2.5.5, its Fourier transform and its matrix library. This program does the same single operations in the same order without them (fit.c names these free libraries and their licences): which products take part in a fused step, how a matrix of five rows is inverted, how a transform of length 16 or 32 is cut into factors. So the bytes do not depend on processor, compiler or library, as long as the compiler does not fuse products and sums by itself (-ffp-contract=off in make.sh).

## What Lean reads while it compiles such a file

Only the imported modules. No data file.
