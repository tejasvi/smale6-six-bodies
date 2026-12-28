# Roots over corner boxes

A program with its tables. It writes 728,679 of the 773,392 Lean files of the package `WDL1.R6P` byte for byte; the other 44,713 are texts, in the folder roots-over-corner-boxes-rest-as-texts.

    bash make.sh WDL1.R6P.RG.c1031_r6_mix1_s7a0b1_q0_g0_L406_d8495375 OUT      one file
    bash make.sh --light OUT 16                                                 all but the certificate files
    bash make.sh --all OUT 16                                                   all
    bash make.sh --all OUT 16 0/10                                              a tenth of them; the shares are numbered 0/10 to 9/10

| files | number | what they hold |
|---|---|---|
| `WDL1.R6P.RG` | 159,789 | the tree of boxes over the corner box, and the theorem `root` |
| `WDL1.R6P.RS` | 159,789 | five rectangles in the complex plane |
| `WDL1.R6P.L` | 218,736 | the boxes of the leaves and a test for each leaf |
| `WDL1.R6P.LK` | 190,365 | the certificates of the leaves |

## What a file says

The masses are described by three positive numbers rho2, rho3 and tau. A *root* is one solution of the equations, followed over a corner box of a cell of this space. The theorem `root : WT1L.RootEx3P ..` says: for all masses of the cell inside the window `WcDiagP 12 60 12` that lie in the corner box and are not left to other files (fold boxes of a list, some corner boxes, rho2 up to 20: `GPH1.restrictFam`), there are complex numbers a2, Pv, e, s, d12, d13, d23 that satisfy the rows `MixRows` and the linear relation of the class between Pv and a2, with e and s not 0. The branch says where a2 lies (`GPH1.famThr3 (1/64) (5/4)`): |a2|^2 at least 5/4 with a2 above (0) or below (1) the real axis, between 1/64 and 5/4 (2), below 1/64 (3). The block of distances of the solution lies in the union of the sets of the leaves (`treeImgCP`) and has the separation property `RootSepD2` with the five rectangles.

A certificate is a Krawczyk test in whole numbers at scale 2^80: over the box of the leaf one zero of the six equations of a chart exists and moves continuously. The kernel checks it.

## How the texts are made

* `data/roots/NN.zst`: one root a line (JSON); NN is the CRC-32 of its name modulo 64. `program/records.py` says what the fields mean: the tree, the rectangles, the settings of its files. The boxes of all leaves follow from the tree and the corner box.
* `program/r6p_text.py` writes the four texts from such a record.
* A certificate has 642 numbers. The table holds a rough start (at the first leaf, and where the way from the leaf before is too long); `program/certificate.py` finds the zero by Newton's method and computes slope, inverse matrix, its derivatives and the radii. `data/charts/` holds the equations of the charts, as they stand in Lean.
* THE LAST DIGITS come out on every processor. The certificates were found with numpy, whose library takes the steps of small linear systems and products in another order on processors with AVX-512 than on those without. Our files were made on both kinds, and the table names the one of each file. `program/linear.c` takes these steps one by one, in either order, so nothing hangs on the reader's processor or on numpy's library any more. The other three kinds of files are whole-number arithmetic.

## Versions and times

Python 3.13 or 3.14 with numpy 2.5.3 and mpmath 1.3.0 for the certificates; the other files need the standard library only. `zstd`; gcc and g++ with GMP and quadmath for three small helper programs and one small library; the first call compiles them into a folder of the temporary directory (`TMPDIR`), never into this one.

The 538,314 light files take 13 processor minutes together. A certificate file has 14 certificates on the average and takes about one processor second; all of them some 50 processor hours.

Tested from this folder alone: all 728,679 files on an AMD processor, and all of them once more on an Intel processor with AVX-512 switched off in numpy and in its library. Every file had the SHA-256 of the text that was compiled, both times. 64 files by single calls on a bare Debian 13 (Python 3.13.5, gcc 14.2, no network): the same.

The texts were compiled with Lean 4.35.0.
