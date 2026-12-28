# Files of five kinds: trees, covers and pieces

These are texts, not a program: 74,639 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them (one module name a line, sorted), `MAP.tsv` has one line for each kind: the pattern of its names, how many there are, the theorem above them, and one sentence what such a file says.

## Kinds of files

* 24,363 files `GBINL(\..*|(_[^.]*)?)`: some boxes of a chart, each with the labels that are open on it and a small tree of cases: for each the kernel computes that all tests of the tree pass, and which smaller boxes are left over (treeCheck).
* 22,551 files `GBIN[0-9]+S(\..*|(_[^.]*)?)`: some boxes of a chart, each with the labels that are open on it and a small tree of cases: for each the kernel computes that all tests of the tree pass, and which smaller boxes are left over (treeCheck).
* 16,868 files `C[0-9]+BII(\..*|(_[^.]*)?)`: pieces of a cover for input 20, in the second of two charts for zeros that run off: for each piece of a range the kernel's tests of all its parts answer yes (PZokII).
* 8,407 files `C[0-9]+NRCOV(\..*|(_[^.]*)?)`: cells of a cover for input 20: the kernel tests lists of pieces and their exclusion (pieceAllE2N, pieceLatOKN, killAllOK5), and all answers are yes.
* 2,450 files `BrL[0-9]+C(\..*|(_[^.]*)?)`: some boxes of a chart, each with the labels that are open on it and a small tree of cases: for each the kernel computes that all tests of the tree pass, and which smaller boxes are left over (treeCheck).

## Size

The texts together take about 2 GB packed. Their compiled files take 96 KB each in the mean, packed.

## What Lean reads while it compiles such a file

The imported modules and nothing else. All texts of this folder were searched for names of files and for the words with which Lean reads a file or starts a program (`natfile%`, `include_str`, `IO.FS`, `IO.Process` and their like); none has one.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 74,639 files 25,619 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of these lines other folders give a part of the files now, and what stays here, 1,256 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `GBIN1S` | 339 | one statement a box: every admissible point of the box has a record with the strip facts (`PB`) |
| `C143NRCOV` | 917 | the four tube facts over a box of masses (`Four`), passages between neighbours, seams and covers; the tests of the sentence in a smaller part |
