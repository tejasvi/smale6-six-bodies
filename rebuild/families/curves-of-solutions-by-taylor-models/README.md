# Curves of solutions, enclosed by Taylor models with whole numbers

A program, grade A: it writes the same text byte for byte. 6,595 files: `KP4TM..` (3,936), `CDGTMP0A..`, `CDGTMTLD..`, `CDGTMTI..`, `CDGTMRowSeg..` (175) and `HUTMP..` (2,484). As texts they have some 4 GB; this folder has 3 MB.

    bash make.sh KP4TMP4L07D02g0_kp_v1 OUT

writes `OUT/KP4TMP4L07D02g0_kp_v1.lean`. Python 3 is enough, on any machine; the folder reads nothing from outside of it.

## What such files say

Near an equilibrium shape with a vanishing mass the solutions form curves. In two charts (`C42ii`, `C42iii`) they are zeros of eleven polynomial equations in eleven unknowns and a small parameter. A curve is cut into pieces. For a piece the centre is `X + V s + W s^2`, with `|s|` at most `tauN / 2^34`, and there is a box round it. The files of a piece:

* `Tbl`, `TblChk`: the powers of the twelve coordinates along the centre, as Taylor models in `s`: polynomials whose coefficients are whole numbers in units of 2^-256 with an error, and a bound for the rest;
* `V00` to `V10`: the eleven equations along the centre. The terms of an equation are taken six at a time; the kernel evaluates each part and finds that it lies in the model which the text gives, then the parts are added;
* `D00g0` to `D10g.`: the same for the partial derivatives, eight terms at a time;
* `BoxK`, `B00g0` to `B10g.`: how much the derivatives change over the box round the centre;
* the file without an ending joins these facts (`tmv`, `tmj`, `boxl`);
* `KP4TMTLD..`, `CDGTMTLD..`: the numbers of the piece; `KP4TMTI..`, `CDGTMTI..`: the theorem `tube`: for every parameter in the piece the box holds exactly one solution, and it lies in the box with 3/4 of the radii too.

`CDGTMRowSeg00` to `10` hold the equations of the chart `C42iii`, cut in lists of 256 terms. (The equations of `C42ii` in this form are hand work of the library.)

## What the program does

All numbers in the texts follow from the equations and from the numbers of the piece by whole-number arithmetic: products, sums, and divisions rounded up, step by step as the Lean definitions do them. So a number in the text is the one that the kernel finds, and nothing depends on the machine. The numbers of a piece (centre, radii, and an approximate inverse of the matrix of derivatives) came from Newton's method with many digits; they are stored.

## Files

* `program/taylor.py`: the arithmetic of the Taylor models.
* `program/line_c.py`: the files of one piece. `program/small_files.py`: the short files beside them.
* `program/write_one.py`: from the name of a module to the call; the wording of the three packages stands there. The first edition of the program had a few other names for small theorems, and a shorter last proof when the piece begins at 0; three pieces of length 0 have one more comment.
* `data/lines_C42iii.json.xz`: 50 pieces, `data/lines_C42ii.json.xz`: 46 pieces, whole numbers in units of 2^-256.
* `data/equations_C42iii.json.xz`, `data/equations_C42ii.json.xz`: the terms of the equations. The first number of a term holds the twelve exponents, eight bits each, the second is the coefficient.

One more line of the same kind, `HUTMP30_1..` (56 files), was written by two older editions; it stands among the texts.

## Time and memory

A file takes less than a second to 40 seconds (the last file of a piece needs all box sums), with 0.1 GB of memory; all 6,595 together 3 hours of one processor.

## What was compared

All 6,595 files were written by this program in its present form, and the SHA-256 of each was held against the published list: all are the same (AMD processors, Python 3.14.4). Thirteen files, one of each kind, were also written with the Python 3.13.5 of Debian 13: the same. Five files lie in `samples/`.

## Versions

Python 3.13.5 and 3.14.4, nothing beyond the standard library. Lean 4.35.0 and Mathlib as for the whole proof, `Elab.async` is switched off in the texts. While it compiles such a file, Lean reads nothing but the imported modules.

## Stored heads

The head comment of a file names a maker and an edition of the program; it is part of the text and stays.
