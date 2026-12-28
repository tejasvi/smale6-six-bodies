# Cells in flat charts: the files that are given as texts

15,493 Lean files of the packages `FWSW`, `FWSE` and `FWSU`, named in `texts.list`, one a line. They are of the same kinds as the files that the program in the folder `cells-in-flat-charts` writes; its page says what the files of a cell prove and what the three charts are.

* `names/cells.xz`: files of 42 cells. For some of them the tree of boxes with the approximate solutions, from which the program starts, was not kept; for others the program does not give the same bytes, because the certificates were found by another search or a few files were made again later. The certificates in the texts are complete by themselves.
* `names/charts.xz`: the equations of the charts as short programs in whole numbers, and lemmas that hold for every cell in such a chart.

Lean 4.35.0. A file reads nothing and starts nothing while it compiles; its imports are the charts and the kit of the tests in the library, and files of its own cell.
