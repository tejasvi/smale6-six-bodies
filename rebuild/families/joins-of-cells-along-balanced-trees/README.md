# Joins of cells along balanced trees

This folder writes 781 long Lean files of input 1, in six packages (`H5PqF1G..`, `H5Pw..B..G..`, `H5PupA..G..`). A box of a chart is cut into cells, and the tests of the cells stand in modules of their own. The modules here join them, so that one theorem stands for a larger box. The other joins of the same input come from other folders.

`names/` has the names, one list for each line of `MAP.tsv`; the last field of `MAP.tsv` says what the modules of a package state, the fourth one which modules use them.

## What such a file says

For each module of tests that it joins, a file first turns the answers of the tests into a theorem about the box of that module: `leaf_<module>` for one part of the box, and `root_<module>` for the whole box, where the parts are put together along a balanced tree (`PackW.allR_split` cuts a row of numbers in the middle, `PackW.allR_one` stands at its end). Then the boxes of these modules are put together in the same way, along the tree `T_<n>` that cuts the larger box `U_<n>`. Some boxes are so simple that the file computes their test itself: `kcheck ui_<n>`, over the box `U_<n>` with a small tree that stands in the same line. The conclusion for each larger box is `uroot_<n>`: no solution has its coordinates in it, apart from the regions that other files treat.

## How the texts are kept

A text of this kind is long (9.2 MB on the average, the longest one has 63 MB) and says little: the same few lines again and again, with other numbers, and nearly every number follows from the ones before it. So the folder keeps

* the patterns of the lines, each once in a table;
* a proof along a balanced tree as one line: its name, the form of its ends, how many they are;
* which pattern comes next, where that is not the likeliest one;
* for the numbers, the rule that gives them where it changes (the last number, the one at this place last time, that one plus or minus one, the child that comes before the last one, ..), and the numbers that no rule gives, the small trees among them.

This takes some 32,000 bytes a file. `program/lines.py` has the rules and puts the lines together again; `program/table.py` reads the tables; `program/make.py` finds the table of a file; `data/index.tsv` has for every table its number, the number of its files, the first and the last one; `data/tables/<number>.tab.gz` are the tables (hexadecimal digits, packed with gzip).

Only names and whole numbers are used, so the bytes are the same on every machine. A wrong table cannot give a wrong theorem: Lean checks everything again.

## How it is called

    bash make.sh H5PqF1G0193 OUT

writes `OUT/H5PqF1G0193.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` (3.8 or later; `PYTHON=..` names another one) with its standard library, nothing else, and reads nothing outside this folder. A file takes from one second to half a minute, because the files before it in its table are read first.

## Same bytes

Every one of the 781 files was written once by this folder, with nothing but Python 3.13 and its standard library, and its SHA-256 compared with `data/new_sums.tsv.xz`: 781 the same, none other, none missing.

**Neutral head.** Every text begins with one plain comment `/- .. -/`. It named the program that wrote the file and a folder of ours; here a neutral one stands in its place, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled.

## Compiling

Lean 4.35.0. The options of these files were not collected; `MAP.tsv` has the usual ones with a question mark. A file needs the compiled files of its import lines and nothing else. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
