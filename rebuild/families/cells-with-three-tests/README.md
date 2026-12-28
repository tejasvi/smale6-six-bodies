# Cells with one solution, or with two close ones, under three tests

31,148 Lean files of input 33 in four families (`MAP.tsv`):

* `R3CKD` (19,653 files) and `KZE3BZ` (4,092): cells of certified tubes. A cell is a small box of the chart coordinates of the masses with polynomial centres of the solution and of the forcing terms, all integers. Theorem `k` says that a property used by the files above holds at every solution in the tube over the cell; the kernel computes it (`by decide +kernel`) leaf by leaf, for each pair of signs with one of three tests.
* `DKPC` (6,839): cells and parts of cells over another base, and files that use the finished cells of a tube (for instance `DKPC.HEZ0544KA`, theorem `killed`).
* `KZP` (564): four cells in which two solutions lie close together, their leaves, the covering, and the closing theorems.

They were printed first by three short programs out of tables of cells that a search had found. This folder holds what they printed; it does not repeat the search and computes no test.

## What the program does

    bash make.sh MODULE OUT             writes OUT/<path of MODULE>.lean
    bash make.sh all OUT [LANES]        all files
    bash make.sh --list FILE OUT [LANES] | --sums OUT [LANES] | --names

A file with a cell repeats the centre polynomials of this cell: they stand in the file that certifies the cell and that the text imports (the list `cenSt`, hexadecimal digits), and once more in the text itself (the list `st`, 20 whole numbers of some 2,400 decimal digits each, half of the text and more). `data/` holds the texts with the name of the cell in place of the list; the program reads the list out of the imported text and writes it in decimal digits. Everything else is stored as it is. A list stands in 26,247 of the 31,148 files.

So the imported text must lie in OUT before (`INPUTS.tsv`): 2,335 files `R3CKS`, which go out as texts in the folder end-chart-cells-second-part-as-texts, and 1,588 files `C147E`, which the folder cells-of-trees-over-root-boxes writes. If one is missing, the program names it and stops with code 3. The names of all files that are read are in `names/read-from-R3CKS.txt` and `names/read-from-C147E.txt`. The other 4,901 files need nothing from outside.

Python 3.8 or later with its standard library is enough. One file takes a fifth of a second, all files 11 seconds on 24 processors. Many calls side by side into one OUT do not disturb each other. Every text is held against its checksum in `data/index.tsv.xz` before it is written.

## Size

`data/` has 238 MB; the texts have 3.06 GB, or 862 MB in the usual packs.

## Tested

Under a bare Debian 13 (Python 3.13.5): all 31,148 files were written; 31,134 have the SHA-256 of the list of the texts of the proof, the other 14 that of `names/comment-changed.tsv` (below). 96 files by lot, 24 calls side by side, into a folder with a space in its path: 96 right. With one digit changed in an imported text the program refused the file. The four files in `samples/` are of those that need nothing from outside, so they can be made in an empty place.

## Neutral head in 14 files

In 14 files (`DKPC.HEZ0433KA` and others, all names in `names/comment-changed.tsv` with the SHA-256 of the new text) the comment `/-- .. -/` before one theorem named an hour. The hour was taken out together with its brackets, nothing else is changed, the number of lines is the same. Lean stores this comment, so the compiled files of these 14 have another SHA-256 than ours; statements and proofs are the same.

## Compiling

Lean 4.35.0. The files read no data file and start no program. For `KZP` the options are known; for the other three the usual one stands in `MAP.tsv` with a question mark.

## Stored heads

The first comment of a text (`/-! .. -/`) names the program that printed it and the cell; the compiled file holds the same comment.
