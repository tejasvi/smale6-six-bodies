# Closings of the core: two-cluster cells

`texts.list` names 1,391,193 Lean files, `library.list` 80 files written by hand.

A unit of the core is a list of small boxes of the parameters (the two mass ratios and the size variable) for one of the four roots of a quartic equation; some units are a handful of whole cells. For each unit two files stand side by side:

* `M1LACore.<unit>` (folder covers-and-closings-of-the-core) lists the certified tubes that can hold a zero of the system over the boxes of the unit and proves that no zero lies outside of them;
* `HVRKM.CoreKill.CoreP<unit>V<n>` (here) names, for every tube of that list and for both signs of its lift, the theorem that excludes it, and joins them to one statement. In most files (361 of 370 drawn by lot) it speaks of the small boxes of the unit (`B<n>_leaves`): over each of them there is a root of a quartic equation in the stated rectangle, and no curve of solutions with positive masses ends at a point over the only root there, apart from the kinds of ends that other files treat. In the others it speaks of whole cells (`cellsP`, for some units also `closedP` over a whole range).

`HVRKM.CoreKill.Block..` and `HVRKM.CoreKill.Cell..` join the units of a block and of a whole cell of the grid. The number behind `V` only tells the round in which the file was written.

## Why texts and no program

The writer of these files repeats to the byte, but it reads an index of all 33 million exclusion theorems of the core, which is larger than the files themselves (some 7 KB each when packed together).

## Compiling

Lean 4.35.0, one thread, `-DElab.async=false`. A file needs the compiled files of its import lines and nothing else: it reads no data and starts no program. The time goes into loading the many imported files; a few with very long import lists need more than 45 GB of memory.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,391,273 files 14,021 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
