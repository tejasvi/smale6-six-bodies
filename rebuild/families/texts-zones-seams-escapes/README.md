# Short texts of one of the statements: zones, seams, tubes, escapes

These are texts, not programs: 1,290,409 Lean files of 56 packages, about 96 GB plain, 23 GB packed (sorted by name, zstd with a window of 128 MB). `texts.list` names them, `MAP.tsv` says for each package how many files it has, which statements need it and what a typical file says. A table beside the packs gives for every text its SHA-256 and its pack.

## What the files say

They belong to one of the statements (input 20), a few to two others. Three kinds of files make up most of it:

* Files with numbers and one test: a list of integers (centres, approximate inverses, radii, boxes) and a theorem that the kernel proves by computing a boolean function on them (`decide +kernel`).
* Files that turn such a test into a statement over real or complex numbers: a disc or tube holds exactly one solution, two neighbouring tubes agree on their common edge ("seam"), a piece of the solution set is excluded.
* Files that join the pieces of a cell, a band or a column.

The largest packages: `C143Cor2P` (discs that cover a zone near one point: data `D<n>`, their tests `D<n>R`, `D<n>J`, `D<n>Dec`, type `D<n>Ty`), `C143NrTri1` (steps from one tube to the next: `..o`, `..i`, each with a file `..C` that states the inclusion), `C143ESC`, `C13ESC`, `C9332ESC`, `K45ESC`, `F1ESCST`, `EsubL` (regions where the solutions leave every bounded set), `C3RC` (covers of rows by trees), `C143TRIO`, `C143CF` (bands of three merging solutions), `C143PZH`, `S35PZII` (data of single pieces), `G7H4TSeam`, `CPLXTSeam` (edges between bands).

## Where the numbers come from

They were found by programs that follow known solutions in floating point, round, and enlarge radii until the integer tests pass. The texts hold the numbers that passed; nothing about the search enters a proof.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options that a file needs stand in the file itself (`set_option`).

## Comments

In 112,421 of the texts a comment was shortened before they were packed (names of files and programs that mean nothing outside); the code of these texts was not touched, and the number of lines is the same. A comment of the form `/-- -/` or `/-! -/` is stored in the compiled file: where such a one was shortened, the compiled file differs from the first one in this comment and in nothing else. For 191 texts there is a second version that differs in comments or blank lines only; both give the same compiled file up to stored comments, and which of the two was compiled first cannot be told any more.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,290,409 files 285,479 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of these lines other folders give a part of the files now, and what stays here, 17,418 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `C13ESC`, `C9332ESC` | 14,016, 937 | two cells of a list have the same zero over their common masses (`Jn`), or over those on one side (`Ax`): nearly half of the files; the cells of such a list with their data (`DC`); every zero of a cell has a kill (`Kd`); lists of cells, and the tests of the cells of a list one after another |
| `C143MCH1W3` | 2,465 | nearly all: the kernel's tests behind the sentence, for one box and one pair of solutions each (`checkFoldPairKraw`); a few files state it (`VCheckOK`, `VWitOK`) |
