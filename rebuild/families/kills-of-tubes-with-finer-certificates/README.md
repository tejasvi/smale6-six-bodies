# Tubes that are closed on finer certificates

A program with its tables: it writes the 32,985 Lean files whose module names begin with `ANFH.`, each byte for byte as it was compiled.

    bash make.sh ANFH.F1AG4t.FCw20AG4k134d0_f0 OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

## What a file says

A tube is a certified branch of solutions of the equations in one chart (six complex unknowns over a box of three real parameters): over every point of the box there is exactly one solution within given radii of six polynomials. The tubes themselves stand in the files `FCF.Box.<chart>.<tube>`; one such file holds several of them, `c0`, `c1`, ... The file `ANFH.<chart>.<tube>_f<number>` closes the tube with that number:

    theorem c (H8 : the check of the tube) : TF ..

`TF` (`ANFL.Tube.TF`) says: for every point of the box whose first two parameters are positive, and for every solution of the chart equations there that lies inside the tube, one of the alternatives in the list of the chart holds (`Alt`), for the solution itself and for its partner, in which the unknowns 3, 4 and 5 (counted from 0) have the other sign. In the charts `F1AG5bt` and `F1C2G5bt` (295 files) the predicate is `TF5`: the same, but in the partner the unknowns 1, 3 and 4 have the other sign. The files `FCK..` put these theorems together for a whole cell.

The proof is a test in whole numbers along trees that stand in the text: an inner node halves the box in one of its three directions, a leaf names the alternative that is tested on the whole part.

For most of these tubes the certificate that belongs to them is too coarse for these tests. So all files but 2,746 hold finer certificates: of higher degree for the whole box (names `f6`, `f7`, `f9`), or for parts of it (names `h0_0a1b`: halved in the directions 0 and 1, the lower and then the upper half), prove that each lies inside the tube, and decide on them. The 2,746 decide on the tube's own certificate.

## What the program does

* `program/certificate.py` computes a certificate over a box from a point near the branch: Newton steps to the solution, the solution and the inverse of the Jacobian matrix as power series, radii. All in double precision, rounded to integers over 2^64. Nothing in it has to be trusted: Lean checks every certificate with exact integers (`checkE`).
* `program/kills.py` puts the numbers into the text.
* `program/write_text.py` finds the entry of a module and starts the first two with the right setting (below).
* `data/charts.json`: the equations of the 14 charts as straight-line programs.
* `data/entries/`: for every module the numbers of its tube (box, radii, 672 coefficients, as in the file of the tube), the text with a mark in place of every long number, and one letter for the setting. 500 modules in a file, sorted by name; `data/entries.tsv` has the first name of each.
* `data/sums.tsv.zst`: the SHA-256 of every published text. The program holds each text that it writes against it. If they differ, it writes the text all the same, says so in one line, and ends with code 3.

The program reads nothing from outside this folder.

The trees and the choice of the finer certificates were found by a search in floating point; its results stand in the entries, the search is not in this folder.

## What does not repeat to the byte everywhere

The last digits of the certificates depend on the order in which the library for linear algebra adds up. Two kinds of processors were at work, so an entry has a letter:

| letter | variables, set before Python starts |
|---|---|
| a | `OPENBLAS_CORETYPE=SkylakeX` |
| c | `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512` |

The program sets them itself. Tested with numpy 2.5.3 (the wheel with its own OpenBLAS) on Debian 13, on an AMD processor with AVX-512: under Python 3.14.4 all 32,985 texts have the listed SHA-256, under Debian's own Python 3.13.5 all of 240 drawn by lot. The command `zstd` has to be there.

Letter `a` needs a processor with AVX-512. Tried on one without it (AMD, Zen 3, AVX2 only): 10,223 of the 32,985 texts have the listed SHA-256 there too, namely the 7,477 with letter `c` and the 2,746 without finer certificates. In the other 22,762 the last digits of the finer certificates come out differently (so in all 1,527 that were tried; the definitions that end in `_rR`, `_rI`, `_X`, `_Y`), and nothing else in the text. On another processor the last digits differ, and Lean accepts the files all the same (30 of 30 tried, drawn by lot). Names and statements of all theorems stay the same, and the statement of theorem `c` names only the numbers of the tube itself, which do not change.

## Time

About half a second for each finer certificate, on average about 0.8 seconds a file on one processor, some seven processor hours for all files.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
