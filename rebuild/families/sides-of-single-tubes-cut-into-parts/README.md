# Sides of single tubes, the box cut into parts, input 3

A program, grade A: it writes the same text byte for byte. 6,374 files: `CEFQ.F6_..` (2,845), `CEFU.U_..` (1,410) and `RCTH.TPL..` (2,119), together 7.3 GB of text, out of 175 MB of tables.

    bash make.sh CEFQ.F6_F4_nTPL1UB70496_0 OUT

writes `OUT/CEFQ/F6_F4_nTPL1UB70496_0.lean`. `bash make_many.sh NAMES OUT LANES` writes all files that the file NAMES names (one name a line), with LANES processes; the C files are then compiled only once.

## The texts of the tubes have to be there first

The program reads the numbers of the tubes out of the Lean texts of their bundles: `C7T.<bundle>`, and `C7L.<bundle>` where the bundle takes its numbers from its short form, together 6,086 modules. The folders `bundles-of-certified-tubes` (5,865 of them, a program) and `certified-cells-of-further-families` (221) give them; they have to stand below OUT at their path, for instance `OUT/C7T/TPL1UB70496.lean`. `INPUTS.tsv` lists them, `names/needs.tsv.zst` says which file needs which. For the three samples `data/tubes/` holds the numbers that are read, so that they can be written alone. When a text is missing, the program says its name and stops.

## What such a file says

A tube is a box of three real parameters over which the six equations of a chart have exactly one solution within given radii of six centre polynomials. It has two sides, `A` and `B` (`C7E.t<tube>.set false` and `.set true`), the two signs of a square root. The theorems `firstA`, `firstB`, `upA`, `upB` say `RLF1.LeafCloseDXrG 0` of a side: every heavy mixed end of a curve of solutions, of the class of the tube, whose gauge point lies on the side is closed, for all masses of the end bodies. `heavyA` and `heavyB`, in a few files, say it only above a stated ratio of the masses. The files `CEFU.U_..` treat, with some exceptions, the part of a tube on which the second parameter lies above a stated bound.

The box is cut into halves until a test holds on every part. For each part the file has

* a certificate of its own, sharper than that of the tube: the box `b`, centres `ce` of degree 8 and an approximate inverse `ys` as packed whole numbers over 2^64, radii `ra` and `ri`; the test `ok` (a parametric Krawczyk test in whole numbers) says that at every point of the part exactly one solution lies within the radii;
* the differences `dl` between its centres and those of the tube, written in the coordinates of the part, and the test `cu`: the small ball lies inside the old one, so both hold the same solution;
* polynomials `st` near the reciprocals of the denominators, near the entries of a 3 x 3 inverse and near some values, and the test `t` or `td`: some forty expressions computed with Taylor polynomials and whole numbers; from their sizes follows that no such end lies over the part, or that no real positive masses belong to it.

Lean evaluates every test again; the program is not trusted.

## What the program does

* `program/certificate.py` makes the certificate of a part from its box, its orders and the centre polynomials of the tube: start in the middle of the box, Newton's method to the Chebyshev nodes, fits, rounding, radii by the whole-number test `program/c/row_test.c`. In the files `RCTH` the centres are the fit in double precision, in the others two more Newton steps and two refinements in 80 bits follow. Of 31,062 parts 31,026 are computed; 36 (all of them number 64, whose box has another name) stand in the templates.
* `program/multipliers.py` computes the polynomials `st` as least squares fits in 80 bits. The first computation used a library routine, whose rounding noise no other program repeats; what its numbers differ from the new fits is stored, about 15 bits a number.
* `program/write.py` puts both into the template of the file. `data/templates` has the templates in packs of up to 40 files, `data/rest` the stored differences, `data/index.tsv.xz` says in which pack a file stands.
* `program/charts.json`: the equations of the six charts as straight-line programs; `program/powers.json`: the powers of the nodes in 80 bits; `data/fit_matrices.txt.xz`: the constant matrices of the fits.

The trees of cuts and the choice of the test on each part came from a search that is not repeated; they stand in the templates.

## The same bytes on every x86-64 processor

The last digits of the certificates hung on the processor. All steps in floating point are written out in a fixed order in `program/c`, in the two forms that the files have (letter in the mark of a part: a, or b and B); one machine writes both, nothing has to be set. Two steps need the 80-bit numbers of x86-64 processors (numpy's `longdouble`); on processors that have none the program stops.

Needed: Python 3 with numpy, a C compiler (`PYTHON` and `CC` name them; `NUMBERS` names a library already compiled, which saves time when many files are written). `bash make.sh all OUT LANES [LIST]` writes every file and holds it against a list of sums. Tried: Python 3.14.4 with numpy 2.5.3 and Python 3.13.5 with numpy 2.2.6.

## Time

With a processor that has the fused multiply-add (`make.sh` looks for it; nearly all since 2013), otherwise some twenty times as long: about half a second a part, a second for the start; all 6,374 files in seven minutes with 60 processes on a busy machine.

## What was compared

All 6,374 files were written by this folder, once by `make.sh all` and, as it lies here, by `make_many.sh` with all their names, and the SHA-256 sums of the written files held against the published list: every one is the same. 160 files spread over all packs were written again under Python 3.13.5 with numpy 2.2.6, and 160 with numpy and its library set back to steps without AVX; in both runs the C files were compiled without the fused multiply-add of newer processors, which is then worked out in software: all the same. 48 files drawn by lot were written out of tubes that the folder `bundles-of-certified-tubes` had written just before: all the same. A changed digit in a template and a changed bit in `data/rest` each gave another sum for the one file concerned and none for its neighbours. `names/needs.tsv.zst`, `INPUTS.tsv` and `MAP.tsv` were compared with the index of the folder: the same names, each of the 6,807 in exactly one line of the map.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker, a program and a date; it is part of the text and stays.

## The other 433 files of the three packages

They have no such parts and go out as texts (`texts.list`): 114 files `RCTH` that put the parts of a tube together, 254 files `CEFU.DC_..`, `CEFU.DL_..`, `CEFU.DM_..` on clusters of two bodies, and 65 single files with definitions, programs of the tests and the proofs that they are right.
