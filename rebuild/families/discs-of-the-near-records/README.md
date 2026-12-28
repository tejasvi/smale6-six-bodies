# Discs of the near records

`bash make.sh MODULE OUT` writes one of the 372,974 texts of the packages NPGHS, NPGHS3 and NPGHS6; `bash make.sh @LIST OUT LANES` writes all that stand in the file LIST.

## What such a file says

A leaf of the near problem is a small box of three parameters with one tube around each root. The router covers the same parameters, in other coordinates, by cells; for each cell two discs are given, one for each group of roots, with a centre that depends on the parameters and a fixed radius, and the roots are sorted by them. A file takes the tube of the first unknown for one box and one or two roots, and one or several cells:

* **In cells** (names with `HSC`, theorems `hsubC_..`): for all parameters of the box whose image lies in the cell and every point of the tube, the first unknown divided by a factor of the parameters (`lamB`) lies in the disc (predicate `GSL`).
* **On the whole box** (names with `HS`, theorems `hsub_..`): the same for all parameters of the box.

The proof is a computation of the kernel (`chkC`, `hsubB`, or `hsubSB` and `affB`): a tree of halvings whose parts pass one test or miss the cell, one test on the whole box, or one affine fit over the box that is compared with each disc.

## What the program needs from another folder

One line of one text for each root: `RU` in `NPGPML.<leaf>RecV1`, the tube of the first unknown. These texts come from the folders `near-pair-leaves` and `near-root-leaves-own-boxes`, and they are looked for in OUT. The files of this folder do not import them: the tables `names/needs-*.tsv.zst` say for each file which records it reads, `INPUTS.tsv` names the tables, and `rebuild.py` brings the records by them. For 5,265 files whose leaf stands in another package, and for one root of four more, the tube lies in `data/tubes.tsv.zst`.

## What lies here

* `data/calls.tsv.zst`: one line a module with its writer, its leaf, the name of the record that the head line shows, its pairs of root and cell, and the first digits of the SHA-256.
* `data/cells.tsv.zst`: 43,762 cells with their region, and for both groups the name, centre and radius of the disc.
* `names/needs-*.tsv.zst`: the name of a file and the records that it reads.
* `program/disc.py`: reads one line, lays small input files, calls the writer and compares the text with the first digits of its SHA-256.
* `program/writers/`: the programs that wrote our files. Several versions exist because the rule for the tree and the form of the test changed; the table names the one for each file. They are changed in three ways: comments; four exact shortcuts for speed (large integers are cut in halves, rows of binomials and outcomes of boxes are kept, shifts are sums of products); and the sums of floating-point numbers are written out step by step.

## The same bytes

The writers find approximating polynomials in floating point and then check every number exactly. The last digits hang on `cos` and `pow` of the C library, not on the version of Python. With Python 3.13.5 and glibc 2.41 (Debian 13) every file came out byte for byte, and 249 files by lot came out the same with Python 3.14.4 and glibc 2.43; the test is described at the end. With another C library a text may have other last digits: then `make.sh` says so and ends with code 3. Only the standard library of Python (3.11 or newer) and the program `zstd` are used. On a crowded machine a file took 1.2 seconds on average, the longest one eight minutes; a call reads its tables in half a second to a second, so many files go faster with `@LIST`.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files were compiled with `--threads=1 -DElab.async=false --tstack=1048576`.

## The test

All 372,974 files were written by the programs of this folder, each from its tube, and compared with the published SHA-256: every one is right. Which leaf belongs to a file was read out of the files that use it: there `RU` of the leaf is handed to the theorem and Lean accepts `rfl` for its centres and radii.

Then the way of a reader, with `make.sh` alone: the 5,265 files that need no other folder; 512 files from 387 leaf records of the proof; and four files from two leaf records written anew by `near-pair-leaves`. Every one came out right, and a missing leaf is named.
