# Trees of boxes on one sheet

This folder writes 29,379 Lean files, the modules `CaseIpB2SheetSPk_ML_<piece>_m<number>`. They stand below `CaseIpB2SheetSFinalSingle_v4`.

## What a file says

The states of one sheet are looked at in several charts, eleven of them here; in a chart a state has two real parameters and one complex coordinate, so a box is given by four
intervals (eight whole numbers over 2^40). A file holds up to 120 theorems. Each says that for one box the test of its chart (`checkMainLPAnn`,
`checkMainL4bMain`, ..) answers yes, evaluated by the kernel (`by decide +kernel`). The general modules prove what the answer means: no state of the sheet
lies in the box, up to the side condition of the chart. The statement contains the way to the answer: a tree that halves the box again and again (`split0` to
`split3`), and at each leaf the number of one of some thirty small tests with up to eight whole numbers that make it succeed; at `runGeom` the values that depend
only on the two real parameters are computed, once for the whole part of the tree below it.

## How to call it

```
bash make.sh CaseIpB2SheetSPk_ML_Zero1Out_w1_v1_s001_m000 OUT      # all texts of the piece ML_Zero1Out_w1_v1_s001, in OUT
```

It needs `zstd` and Python 3 without further packages, and it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes one to four minutes of
one processor; a piece has 1 to 271 files, and all files of a piece are made in one run.

With a C compiler the whole-number operations can run in C instead, with the same numbers; a file then takes some four seconds:

```
cc -O2 -shared -fPIC -o models_in_c.so program/fast_models.c
FAST_MODELS=$PWD/models_in_c.so bash make.sh CaseIpB2SheetSPk_ML_Zero1Out_w1_v1_s001_m000 OUT
```

`program/fast_models.py` puts the compiled operations in the place of those of `program/models.py`. At the start it tries every operation in C and in Python and
keeps to Python if a number differs. Where a number does not fit into 59 bits the Python function does this one operation, and everything in floating point stays
in Python.

## What is computed and what is data

`data/pieces.tsv` holds a line for each of the 2,584 pieces: its chart, its box, the number of its files. The trees and all numbers at the leaves are computed:
`program/sheet.py` tries the tests of the chart on a box and halves the box where none succeeds; the tests are the whole-number operations of the Lean
functions, step by step (`program/models.py`). `program/make_certificates.py` cuts the tree into subtrees of a certain weight, one for each theorem.

Three kinds of data are kept because they do not follow from the box alone:

* `data/trees`: the trees of 17 pieces (282 files). In them some small boxes are left out, near points where no test succeeds; other files treat these boxes.
* `data/gaps.tsv`: for 47 pieces (846 files) the places that the search leaves out, 6,197 small boxes in all, each as the way of halvings that leads to it. They lie
  along a curve or around a point where no test succeeds, and other theorems of the proof treat them.
* `data/left_out.tsv`: two theorems that the files of the proof lack. In these two places the search accepts a box that the kernel refused; the theorem was then taken
  out of its file, and another theorem of the proof treats the box.

## Same bytes

All 29,379 files were written once with this folder and `fast_models.c`, every piece as a reader calls it: every file has the SHA-256 that `data/new_sums.tsv` gives
for it. That took 20 hours of one core. 120 pieces with 244 files, drawn at random from all charts, were also written without the C program, every file equal. On a
plain Debian 13 (gcc 14.2, Python 3.13.5) the samples and one piece of every chart came out the same.

The program uses whole numbers and plain Python floating point only, no linear algebra library. Floating point chooses where to cut and which numbers to
try; whether a test succeeds is decided in whole numbers. One start value is a cube root of a complex number, and Python takes the length of such a number
from the C library, whose versions differ in the last digit; `program/same_digits.py` writes this step out as in the version with which the files were made
(Python 3.14.4 with the GNU C library 2.43). Python 3.13.5 of Debian 13 now gives the same bytes as well.

Each text has a neutral head: the first comment of the file in the proof also named the program of its maker; it is a plain comment of the same number of
lines, everything else is as it was, and so is the compiled file. `data/new_sums.tsv` holds for every module
the SHA-256 sum of the published text and that of the text as this folder writes it.

## Versions

Lean 4.35.0. Each file sets `Elab.async` to false itself and reads nothing but the one module that it imports.
