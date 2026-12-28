# Boxes that are shut by a cut of one parameter

48,793 files of the family HD45, with two small files HD2 and HD3. They serve one of the 39 statements on which the last theorem stands. Each parent box is cut into children, as a rule 64. For a child box one file (AT) holds disks for the numbers in
which the equations are written, and one file (ZQ) cuts a parameter r between 1/19 and 1 into pieces and shows on each piece that no root is left. One file for the parent box (P) puts this together: nothing is left in the box.

The files go out as Lean texts, as they were compiled. They were written by programs from tables of a search; the texts hold all numbers, so neither these programs nor their tables are needed.

* `texts.list`: the names, one a line. 68 further files of the family stand in the library.
* `names/kits.txt`: the 101 files of the list that are lemmas, checks and joins.
* Size: some 0.6 GB packed, measured on 844 of the texts (4.5 KB for a ZQ file, 1.7 KB for a P file, up to 38 KB for an AT file).
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.
* While Lean compiles such a file it reads nothing but its imports.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 48,793 files 765 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
