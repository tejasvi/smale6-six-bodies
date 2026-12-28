# Sides of collapse tubes and of pair boxes, the box cut into parts, input 3

A program, grade A: it writes the same text byte for byte. 1,185 files of the package PKK: `SP_..` (768), `E_..` (91), `F_..` (25), `X_..` (45) and the parts of pair boxes `M_..`, `J_..`, `Z_..` (256), together 4.0 GB of text, out of 67 MB of tables.

    bash make.sh PKK.SP_SP2_TCO3UB70078 OUT

writes `OUT/PKK/SP_SP2_TCO3UB70078.lean`. `bash make_many.sh NAMES OUT LANES` writes all files that the file NAMES names (one name a line), with LANES processes; the C files are then compiled only once.

## The texts of the tubes have to be there first

The program reads the numbers of the tubes out of the Lean texts of their bundles: `C7T.<bundle>`, and `C7L.<bundle>` where the bundle takes its numbers from its short form, together 1,486 modules. The folders `bundles-of-certified-tubes` (1,476 of them, a program) and `certified-cells-of-further-families` (10) give them; they have to stand below OUT at their path, for instance `OUT/C7T/TCO3UB70078.lean`. `INPUTS.tsv` lists them, `names/needs.tsv.zst` says which file needs which. For the three samples `data/tubes/` holds the numbers that are read, so that they can be written alone. When a text is missing, the program says its name and stops.

## What such a file says

A tube is a box of three real parameters over which the equations of a chart have exactly one solution within given radii of centre polynomials. There are six unknowns in a plain chart, seven where two bodies fall together (`TCO..`), twelve or fourteen where two solutions lie close to each other and are described together by their middle and their half difference (`..P0..` to `..P3..`). A tube has two sides, `A` and `B`, the two signs of a square root.

* `SP_`, `E_`, `F_`: `sizesA`, `energyA`, `firstA` (and `B`) say `RLF1.LeafCloseDXrG 0` of a side: every heavy mixed end of a curve of solutions, of the class of the tube, whose gauge point lies on the side is closed, for all masses of the end bodies.
* `X_`: `killA`, `killB` say `RG.RestBoxKillAll` of a side: no end of a curve of solutions has its point over it, whatever the masses, apart from three special kinds of ends.
* `M_`, `J_`, `Z_`: the same two kinds of statements for both solutions of a pair box, or for one part of it, which another file joins.

The box is cut into halves until a test holds on every part. For each part the file has a certificate of its own, sharper than that of the tube: the box `b`, centres `ce` of degree 8 and an approximate inverse `ys` as packed whole numbers over 2^64, radii `ra` and `ri`, and the test `ok` (a parametric Krawczyk test in whole numbers): at every point of the part exactly one solution lies within the radii. `dl` are the differences between its centres and those of the tube, written in the coordinates of the part, and the test `cu` says that the small ball lies inside the old one: both hold the same solution. Then come polynomials `st` near some reciprocals, and tests of sizes and signs with Taylor polynomials and whole numbers from which the statement follows. Lean evaluates every test again; the program is not trusted.

## What the program does

* `program/certificate.py` makes the certificate of a part from its box, its orders and the centre polynomials of the tube: start in the middle of the box, Newton's method, fits, rounding, radii by the whole-number test `program/c/row_test.c`. The centres are computed in 80 bits, in most files as Taylor polynomials out of the solutions on a torus of complex parameters, in the others by a refined fit at real nodes. 18,530 parts are computed; they make up nine tenths of the bytes.
* `program/write.py` puts them into the template of the file (`data/templates`, in packs; `data/index.tsv.xz` says in which pack a file stands). The trees of cuts, the polynomials `st` and the numbers of the tests came from a search that is not repeated; they stand in the templates, and so do a few parts of pair boxes that use the numbers of the tube itself.
* `program/charts.json`: the equations of the charts as straight-line programs; `program/powers.json`, `program/roots.json`: the powers of the nodes and of the 13th roots of unity in 80 bits; `data/fit_matrices.txt.xz`: the constant matrices of the fits.

## The same bytes on every x86-64 processor

The last digits of the certificates hung on the processor. All steps in floating point are written out in a fixed order in `program/c`, in the two forms that the files have (the letter a or b in the mark of a part); one machine writes both, nothing has to be set. Some steps need the 80-bit numbers of x86-64 processors (numpy's `longdouble`); on processors that have none the program stops. The order of the operations in `program/c/systems.c` is that of OpenBLAS and numpy (BSD-3-Clause), the code is our own.

Needed: Python 3 with numpy, a C compiler (`PYTHON` and `CC` name them; `NUMBERS` names a library already compiled, which saves time when many files are written). `bash make.sh all OUT LANES [LIST]` writes every file and holds it against a list of sums. Tried: Python 3.14.4 with numpy 2.5.3 and Python 3.13.5 with numpy 2.2.6.

## Time

With a processor that has the fused multiply-add (`make.sh` looks for it; nearly all since 2013), otherwise some twenty times as long: half a second to two seconds a part, a second for the start; all 1,185 files in seven minutes with 48 processes on a busy machine.

## What was compared

All 1,185 files were written by `bash make.sh all` of this folder, and the SHA-256 sums of the written files held against the published list: every one is the same. 49 files spread over all packs were written again under Python 3.13.5 with numpy 2.2.6, and 50 with numpy and its library set back to steps without AVX; in both runs the C files were compiled without the fused multiply-add of newer processors, which is then worked out in software: all the same. 24 files drawn by lot were written out of tubes that the folder `bundles-of-certified-tubes` had written just before: all the same. A changed digit in a template gave another sum for the one file concerned and none for its neighbours, and with a changed digit in the box of a part the program stopped. `names/needs.tsv.zst`, `INPUTS.tsv` and `MAP.tsv` were compared with the index of the folder: the same names, each of the 5,736 in exactly one line of the map.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker, a program and a date; it is part of the text and stays.

## The other 4,551 files of the package

They hold no certificates of parts and go out as texts (`texts.list`): 4,413 sides of tubes and pair boxes that one test over the whole box closes or excludes (`K_`, `G_`, `S_`, `H_`), 100 joins and heads of pair boxes, and 38 single files with definitions, programs of the tests and the proofs that they are right.
