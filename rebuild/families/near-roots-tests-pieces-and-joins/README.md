# Tubes of the near roots on boxes of the masses: tests, pieces and joins

These are texts, not a program: 369,612 Lean files of the packages `MMN1B`, `MMOK1` and `MMOK1B`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. The files with the records of `MMN1B` (names that end in `RecV1`) are not among them: a program writes them, folder `tubes-of-the-near-roots`. Of the files here, 351,372 (the tests, the joined tests and the joins) can also be written by the program in the folder `tests-and-joins-of-the-near-roots`, and 16,944 (`MMN1B.KW` and the records of `MMOK1B`) by the one in `tubes-of-the-near-roots`. For the other 1,296 (182 files `MMOK1B.KW`, 1,107 pieces without a box in their name such as `MMN1B.Own..` and `MMN1B.WR..`, seven files `MMOK1.`) this package has the texts only: 1,284 of them lie here, twelve (the seven files `MMOK1.` and five of the pieces, which many files read) stand in the library.

Packed the files in `texts.list` take about 2 GB together. Most of them are tiny (0.05 KB: a file of three kilobytes differs from its neighbour in two numbers); the larger ones are those with names `KW` (53 KB) and the records of `MMOK1B` (0.5 to 3 MB).

## What a file says

A name holds a box of the masses as fractions: `B101o256x465o1024x235o256x1o256x1o1024x1o256x..` has the centres 101/256, 465/1024, 235/256 and the half widths 1/256, 1/1024, 1/256. `R1` is one of the outer solutions, `E..` a box of the inner problem.

* `..R1RecV1`: the records, one for each class of the inner problem: polynomials in the parameters of the box, an approximate inverse and the radii, all as integers;
* `..R1Ch0V1`, `..Ch1V1`, ..: one integer test on one record, checked by the kernel (`chunkBC .. = true`): the class has exactly one solution in its tube over the whole box;
* `..R1Sep0V1`, `..SepG0V1`, ..: some rows of the table of pairs: a class is apart from every later one;
* `..R1V1`: the tests of one root joined; under the condition `hK`, that there are 120 classes, the box becomes a piece of the covering (the files with two boxes in their name do the counting);
* `KW`, `KU`: tubes in a second chart; `KJG`, `KJL`, `KJWB`, ..: two pieces with different records are joined on a common box.

## Where the numbers come from

They were searched: a program follows the solutions of the inner problem over the box in floating point numbers, fits polynomials of degree three, rounds them to integers and halves the box when the integer test fails.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 369,612 files 1,284 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of this line other folders give a part of the files now, and what stays here, 1,102 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `MMN1B` | 1,102 | the pieces without a box in their name: near leaves (`NearLeafK`, `NearLeafKQ`); every root in a stated set belongs to the piece, over the stated masses (`OwnQ`); covers of the near region (`CK..`, 146 files) and their pieces (`PK..`, 146); groups of boxes with their facts (`MM..`, 92) |
