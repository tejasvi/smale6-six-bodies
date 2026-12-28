# Pair boxes cut deep into certified parts, input 3

A program, grade A: it writes the texts byte for byte, those of `RC1N` with a neutral head. 7,781 files `RC1N.M_..` and all 242 files `RCT.TPL..`, together 7.7 GB of text, out of 289 MB of tables.

    bash make.sh RCT.TPL3UC124891_B OUT

writes `OUT/RCT/TPL3UC124891_B.lean`. `bash make_many.sh NAMES OUT LANES` writes all files that the file NAMES names (one name a line), with LANES processes; the C files are then compiled only once.

## The texts of the tubes have to be there first

The program reads the numbers of the tubes out of the Lean texts of their bundles, `C7T.<bundle>` and `C7L.<bundle>` (the short form), together 824 modules. The folder `bundles-of-certified-tubes` writes them; they have to stand below OUT at their path, for instance `OUT/C7L/TPL3UB12489.lean`. `INPUTS.tsv` lists them, `names/needs.tsv.zst` says which file needs which. For the three samples `data/tubes/` holds the numbers that are read, so that they can be written alone. When a text is missing, the program says its name and stops.

## What such a file says

A tube is a box of three real parameters over which the equations of a chart have exactly one solution within given radii of centre polynomials. Where two solutions lie close to each other they are described together, by their middle and their half difference, with twelve or fourteen unknowns in place of six: a pair box. A tube has two sides, `A` and `B`, the two signs of a square root. For a side one of two things is shown: `RG.RestBoxKillAll`, no end of a curve of solutions has its point over it, whatever the masses, apart from three special kinds of ends; or `RLF1.LeafCloseDXrG T`, every heavy mixed end of a curve of solutions, of the class of the tube, whose gauge point lies on the side is closed, for all masses of the end bodies above the ratio T (0 in `RCT`: for all).

Near some pair boxes the tests are so tight that the box had to be cut into hundreds of parts. A file `RC1N.M_<set>_<tube>_<side>_c<number>` or `.._p<number>` holds one to a few dozen of these parts, other files join them. For each part it has a certificate of its own, sharper than that of the tube: the box `b`, centres `ce` of degree 8 and an approximate inverse `ys` as packed whole numbers over 2^64, radii `ra` and `ri`, and the test `ok` (a parametric Krawczyk test in whole numbers): at every point of the part exactly one solution (one pair) lies within the radii. `dl` are the differences between its centres and those of the tube, written in the coordinates of the part, and the test `cu` says that the small ball lies inside the old one. Then the two solutions are separated (`us`, `xp`, `xm`: polynomials for the root of the discriminant and for both solutions), and tests of sizes and signs with Taylor polynomials and whole numbers follow. Lean evaluates every test again; the program is not trusted.

## What the program does

* `program/certificate.py` makes the certificate of a part from its box, its orders and the centre polynomials of the tube: start in the middle of the box, Newton's method, fits, rounding, radii by the whole-number test `program/c/row_test.c`. In `RC1N` the centres are computed in 80 bits, as Taylor polynomials out of the solutions on a torus of complex parameters, in `RCT` by a fit in double precision. 18,072 parts are computed, about four fifths of all bytes.
* `program/write.py` puts them into the template of the file (`data/templates`, in packs; `data/index.tsv.xz` says in which pack a file stands). The trees of cuts, the polynomials after the certificate and the numbers of the tests came from a search that is not repeated; they stand in the templates, and so do 9 parts of centre degree 10 or with a box of another name.
* `program/charts.json`: the equations of the charts as straight-line programs; `program/powers.json`, `program/roots.json`: the powers of the nodes and of the 13th roots of unity in 80 bits; `data/fit_matrices.txt.xz`: the constant matrices of the fits.

## The same bytes on every x86-64 processor

The last digits of the certificates hung on the processor. All steps in floating point are written out in a fixed order in `program/c`, in the two forms that the files have (the letter a or b in the mark of a part); one machine writes both, nothing has to be set. Some steps need the 80-bit numbers of x86-64 processors (numpy's `longdouble`); on processors that have none the program stops. The order of the operations in `program/c/systems.c` is that of OpenBLAS and numpy (BSD-3-Clause), the code is our own.

Needed: Python 3 with numpy, a C compiler (`PYTHON` and `CC` name them; `NUMBERS` names a library already compiled, which saves time when many files are written). `bash make.sh all OUT LANES [LIST]` writes every file and holds it against a list of sums. Tried: Python 3.14.4 with numpy 2.5.3 and Python 3.13.5 with numpy 2.2.6.

## Time

With a processor that has the fused multiply-add (`make.sh` looks for it; nearly all since 2013), otherwise some twenty times as long: half a second to two seconds a part, a second for the start; all 8,023 files in seven minutes with 52 processes on a busy machine.

## What was compared

All 8,023 files were written by this folder, once by `make.sh all` and, as it lies here, by `make_many.sh` with all their names, and the SHA-256 sums of the written files held against the published list (for `RC1N` against the new sums, which were taken from the published texts with the hour of the day cut out): every one is the same. 334 files spread over all packs were written again under Python 3.13.5 with numpy 2.2.6, and 335 with numpy and its library set back to steps without AVX; in both runs the C files were compiled without the fused multiply-add of newer processors, which is then worked out in software: all the same. 24 files drawn by lot were written out of tubes that the folder `bundles-of-certified-tubes` had written just before: all the same. A changed digit in a template gave another sum for the one file concerned and none for its neighbours, and with a changed digit in the box of a part the program stopped. `names/needs.tsv.zst`, `INPUTS.tsv` and `MAP.tsv` were compared with the index of the folder: the same names, each of the 11,448 in exactly one line of the map.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Same bytes, and neutral heads

The head comment of every file names a maker and a program, in `RCT` a date as well. In the 7,781 files of `RC1N` a date with its hour was taken out of it, on the same line; nothing outside of the comment is changed. `data/new_sums.tsv.xz` gives for each of them the SHA-256 in the published list and the SHA-256 of the text as it is written here. The 242 files of `RCT` have the sum of the list. Lean keeps a head comment, so the compiled files of these texts differ from the published ones in it. The map says "stored head changed".

## The other 3,425 files of the package RC1N

They hold no certificate, or one that the program does not make, and go out as texts (`texts.list`): joins of parts and further tests for single parts.
