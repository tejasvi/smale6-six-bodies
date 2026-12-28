# Kills by the sign of the masses: tests, kills and charts

This folder writes 286,268 Lean files again: 142,497 files `SEHV.TT.*`, 142,497 files `SEHV.TK.*`, 647 files `SEHV.CSP.*` and 627 files `SEHV.CSG.*`. All of them stand below input 3 (`HREST.RestCellAllFinalV1`).

## What the files say

A *tube* is a box in three real parameters together with a polynomial centre and a radius for each unknown of a chart; another file proves that every solution of the equations over the box that meets the disc lies in the tube. In a relative equilibrium with positive masses the ratio m5/m1 is a positive real number. On the unknowns this ratio is a quotient N/D of two polynomials.

* `SEHV.CSP.<chart>` holds N and D for one chart as straight-line programs, in four forms, with all powers of the small parameters taken out. `SEHV.CSG.<chart>` says what they mean: the map from the chart to the distances and masses, and the step from a test to the conclusion.
* `SEHV.TT.<file>` holds the tests for the tubes of one tube file: for the block (`tA`) and for its mirror block (`tB`) integers `st` for two cofactors, g complex and h real, such that the real parts of -gD and of h²gN are positive on the whole tube. Lean's kernel checks this in whole numbers. It follows that N/D is not a positive real number.
* `SEHV.TK.<file>` draws the conclusion for the points of the tube, `RG.RestBoxKillAll`: no curve of solutions with positive masses ends there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. `killA`, `killB` stand for the two blocks, `killTube` for both. A side that is too rough as a whole is cut in the parameters, and the pieces are put together again.

## How they are written

`make.sh MODULE OUT` writes one file, `make_many.sh NAMES OUT` a list. A test and its kill come out of one run. The program reads

* the text of the tube file that the test imports (`data/groups.tsv` and `data/tube_names.tsv.zst` say which one). It has to stand at `OUT/<its path>.lean`; the folders of the tube families write it (`INPUTS.tsv` names them). For `C7T.*` it also needs the number file `C7L.*` of the same name. If the text is missing the program says its name. The tube file of the sample lies in `data/tubes`.
* `data/scales/PK2/<chart>.lean`: the powers of the scale of a scaled chart (one line), `data/corner_charts.json` and `program/maps`: the maps of the other charts.

The cofactors are found by least squares in floating point, rounded to integers, and tested exactly in whole numbers before the text is written.

## The last digits

The statements of the kills do not depend on the search. A test speaks of the integers `st` and `cs` in its own file, and these come from the search, and with them the sum of the test file; only the kill of the same name uses it. To give the published bytes, the program needs the same arithmetic as the machine that searched the file. There were three kinds: AVX-512 of AMD, AVX-512 of Intel (OpenBLAS there cuts large matrix products at other places, and the table `data/start_table_intel.npy.zst` has other last digits), and AVX2 only. All three are imitated on **an AMD processor with AVX-512**. An Intel processor with AVX-512 gives part of the files with other last digits. A processor without AVX-512 cannot run the routines of the first two kinds: the program then leaves the choice to OpenBLAS, and the 123,149 tests of these kinds come out with other last digits. The 19,348 tests of the third kind need no AVX-512. The search program itself had several editions (`program/editions`, `v2` to `v7e`).

For every test `data/settings.tsv.zst` holds the setting that gave the published files: the edition, the kind of processor and the number of pieces allowed for a side that is too rough. It was found once, by trying. The program runs the file in this setting and compares the two texts with the first eight digits of their sums (`data/sums.tsv.zst`). If they differ, as they may on another processor, it writes its own texts and puts the name into `OUT/other_digits.txt`: the kills then state the same as ours wherever the same sides pass, and the searched integers are others. Every test is held against its inequalities in whole numbers before it is written, on every processor. Four tests with other last digits, written on an AMD processor without AVX-512 and drawn by lot, were given to Lean: it accepted 4 of 4, and the published kills, unchanged, hold over them, 4 of 4.

The charts hold no searched numbers. In a few of them the order of factors in a product came from a set of the Python interpreter and hangs on its hash seed; `data/charts.tsv` has the seed.

## What was compared

Every one of the 142,497 pairs of a test and its kill was written by this folder, from the text of its tube file, on AMD processors with AVX-512 (Genoa), and both files were compared with the published ones by their full SHA-256 sums: all have the same bytes. All 1,274 chart files were written and compared in the same way.

After this comparison `program/make_texts.py` was changed once more, for processors without AVX-512. With AVX-512 nothing is different: for each of the 142,497 tests the search starts with the same command and the same environment as before (checked by a program), and 742 tests from all families, with their kills, written again with the changed file, have the published bytes. On an AMD processor without AVX-512 (Milan) the same 742 tests and kills were all written: the 148 of the third kind with the published bytes, the 594 others with other last digits. All 742 kills have the published bytes there, only the tests differ.

123 more pairs of a test and its kill do not come out with the published bytes: 103 (`SP1PWS9B00000` to `SP1PWS9B00102`) come out with other last digits, from the twelfth digit on, in every setting of the arithmetic we tried; for 12 (`BOXB_M1n10mY`, `BOXB_M1n11mY`) test and kill were taken from two different runs of the program; for 6 (`M2G2K_N2C10B00000`, `M2G2K_N2C12B00005`, `M2G2K_N2C15B00002`, `M2G2K_N2C15B00006`, `M2G2K_N2C15B00007`, `M2G2K_N2C8B00006`) only some of the sides that cross the axis had been cut into pieces, the program cuts all of them or none; `C7T_TCO1TB10000` comes out with one import line more; `R0O2_BR0PY00007_mix3pl_0035` comes out with other last digits in two of its ten tubes. They are not counted above and stand in the folder `mass-sign-kills-texts`.

## Versions and time

Python 3.14.4 (3.12 or later is needed), numpy 2.5.3 (with its own OpenBLAS 0.3.34), zstd; glibc 2.41 or 2.43. No other packages. Lean 4.35.0. A test and its kill take a few seconds on one processor, for half of the files under four, and some minutes for the largest searches; the whole folder took 265 hours of one processor. While it compiles such a file Lean reads nothing but the imported files.

## Heads

The first comment of each file names the program and its maker; it is stored in the compiled file and was left as it is. Short names in the names of modules (`SMT`, `C7T`, `M2G0` and similar) stand for families of tubes.
