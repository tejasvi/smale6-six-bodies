# Certificates by Taylor forms, one light body

This folder writes all 129,125 Lean files of the family `U0LN` again: 126,491 files of certificates and 2,634 joints.

## What the files say

* `U0LN.L.<part>_<number>`: up to eight certificates in a file, each for a small box of masses (three intervals, their ends in units of 2^-40). The kernel computes the test `okH` on the numbers of the file, and the answer is yes.
* `U0LN.C.<part>_<number>`: joints. They put the certificates of up to fifty groups of boxes together, one statement for each group: `Off none a b (box) []`, for all masses in the box of the group the census `ClassCensusNU` of the class (a, b) holds. In the parts H.. the statement is `B4S0.NUhk (HU L_g U_g) q a b (box)`: all masses in the box lie in one of the small boxes `L_g`, `U_g` that stand in the file, or the census of the class holds for the body q, for each of the four bodies. The names that end in x are joints of groups whose certificates were compiled in a second try.
* `U0LN.CU.<part>_<number>`: joints of eleven parts with the same statement as in the parts H..; the small boxes are those of the cell of the group.

## How to call it

    bash make.sh U0LN.L.L48s01_0003 OUT

writes `OUT/U0LN/L/L48s01_0003.lean` and with it all files of the same part. The family has 884 parts; a part has 1,185 certificates in the mean, .6 to .8 processor seconds each, and the program takes up to 32 processors. Needed: Python with numpy and mpmath, and zstd. `PYTHON` names another Python.

At the end `make.sh` compares every file that it wrote with `data/sums.tsv.zst` and prints how many have the published sum. If one has not, it says so and ends with code 3.

## Data

* `data/lines.tsv.zst`: for every part its groups of boxes, one line a group: the boxes (corners in units of 2^-80), the degree and the kind of each. 1,047,133 boxes, 5.4 MB packed. The boxes were found by a search that is not in this folder; from the boxes on everything is computed anew.
* `data/parts.tsv`: part, two settings of the numeric library, and which writer.
* `data/second_setting.tsv`: one part was written on two kinds of processors; its two other settings and the numbers of the files that belong to them.
* `data/not_compiled.tsv`: in 94 parts some certificates were written and never compiled (2,413 files). They are left out, and the joints of these parts are cut to the groups whose certificates all were compiled.
* `data/not_used.tsv`: two joints that the program writes and that the proof does not use. They are left out.
* `data/compiled_later.tsv`: certificate files that were compiled in a second try, in four parts.
* `data/holes.tsv`, `data/holes_of_a_cell.tsv`, `data/parts_by_cell.tsv`: boxes that some joints leave out, and the parts with joints of the form `U0LN.CU`.
* `data/sums.tsv.zst`: the first 8 digits of the SHA-256 of every file, part by part in the order of the names.
* `data/new_sums.tsv`: see below.

## Does it repeat to the byte

Yes, on an AMD processor with AVX-512. This folder wrote the whole family on a plain Debian 13 with Python 3.13.5, numpy 2.5.3 and C library 2.41: 129,125 files, all with the published sum. The same programs, before their comments were taken out and their paths were made relative, had written it once before with Python 3.14.4 and a newer C library, with the same bytes.

One thing is different now: 18 joints of the parts H.. store a comment in which the listed texts name a maker. Here a neutral wording stands in its place and nothing else is changed. `data/new_sums.tsv` has for these 18 files the SHA-256 of the listed text and that of the text as this folder writes it. This comment, `/-- hole boxes meeting the cell (..): .. -/` in front of `def L_g<i>`, stands once in every group, 288 times in the 18 files, and it is a doc comment: Lean keeps it in the compiled file. So the compiled files of these 18 joints differ from those of our build in these comments; their statements and proofs are the same, and every line and column of code is the same as in the listed text. With the wording of the listed texts in its place (it names the maker), each of the 18 texts has the listed SHA-256 again (18 of 18 tried), and then its compiled file is ours.

THE PROCESSOR MATTERS. The numbers of a certificate come out of a floating point computation and hang in their last digits on the kernel of the matrix library and on its block sizes, and the files were written on several kinds of processors. The program sets both (`OPENBLAS_CORETYPE`, `OPENBLAS_L2_SIZE`), so that one machine gives the bytes of all of them:

* 357 parts: `SkylakeX` and `1024`, as on AMD processors with AVX-512
* 268 parts: `SkylakeX` and `2048`, as on Intel processors with AVX-512
* 259 parts: `Haswell` and `512`, as on processors without AVX-512

THIS FOLDER NEEDS AN AMD PROCESSOR WITH AVX-512 (Zen 4 or Zen 5) and numpy 2.5.3 with its own OpenBLAS 0.3.34. On an Intel processor the settings do not imitate the others. On a processor without AVX-512 the parts of the third kind come out right (four parts tried, 560 of 560 files). The first two kinds cannot be written with our digits: `make.sh` says so, the library takes the kernels of the machine, and the program ends with code 3 when the last digits are others. Lean accepts such files all the same: 4 of 4 were tried, and the 5 published joints directly above them hold with them. One part, `H13s01` (567 files), is not written at all on such a processor: its second pass takes the AVX-512 kernels on every machine, so the program breaks off there with `BrokenProcessPool` and code 1.

## What the program reads, and what Lean reads

The program reads nothing outside of this folder. While it compiles such a file, Lean reads nothing but the imported modules.
