# Short files of sixty-eight kinds

These are texts, not a program: 1,372,782 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them (one module name a line, sorted), `MAP.tsv` has one line for each kind: the pattern of its names, how many there are, the theorem above them, and one sentence what such a file says.

## What they say, in three groups

* 1,075,931 files of 45 kinds: the kernel computes a test on the numbers of the file, and the answer is yes.
* 249,678 files of 18 kinds state something for a box, a cover or a piece; the sentence stands in `MAP.tsv`.
* 47,173 files of 5 kinds only hold data that the files above them read.

## Size

The files are short: the texts together take about 6.7 GB packed, and their compiled files 18.6 KB each in the mean, packed.

## What Lean reads while it compiles such a file

The imported modules, and in one kind files of numbers: 54,568 of the 54,676 files `PrefixLeg..` read one or two of them (`natfile% "slab_0000.bin"`), and Lean cannot compile them without these. The folder `checks-that-read-number-slabs` holds these 54,568 texts together with their files of numbers. All other texts of this folder were searched for names of files and for the words with which Lean reads a file or starts a program (`natfile%`, `include_str`, `IO.FS`, `IO.Process` and their like); none has one.

A sixty-ninth kind, `GbPiLo..`, comes out of the program folder `boxes-closed-by-coded-trees-pi-charts` now.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,372,782 files 414,686 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of these lines other folders give a part of the files now, and what stays here, 10,732 files, says something else, in whole or in part (25 to 45 files of each, or all where there are fewer, were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `E1H5T4W2` | 8,481 | two cells of a list hold the same solutions, in both directions (`J..`, 3,454 files); the cells of a list together hold exactly one solution over every point of a chart box (`Piece`; `T..`, 1,905); tables of weights, tested (`TabOK`; `n..`, 953); a solution of one cell in the box of a neighbour lies in a tube of that neighbour (`A_..`). A smaller part holds the numbers of one tube, as the sentence says |
| `TZK` | 1,231 | the numbers of one cell, as definitions; the only theorems are two general ones about programs (`progOK_of_b`, `else_eq`) |
| `R147KLgC..p..` | 843 | lists of cells (`CellsA..`, 745 files) and of regions (`Reg..`, 93), as data that the tests read |
| `PrefixLeg_L..` | 108 | the joins of the tubes of one family (`FamSegOKG`), and the files above the certificates: every chunk, block and exit of the family passes |
| `GBIN1R` | 69 | one statement a box: every admissible point of the box has a record with its facts (`PB`) |
