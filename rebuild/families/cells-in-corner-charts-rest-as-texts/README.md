# Cells in the corner charts: the small families, as texts

1,133 Lean files of the package `E3SQKP`, named in `texts.list`, one a line. They are of the same kind as the files that the program in the folder `cells-in-corner-charts` writes: the certificate of one solution (a few times two or three solutions, written as one) of the field equations over a small box of three chart parameters, one integer test for the whole box, evaluated by the kernel, and the theorems `tube` (exactly one solution in the stated discs) and `loc` (it lies in smaller discs). The page of that folder describes the parts of such a file.

* `E3SQKP.TB_w*` are 989 small cells that join two neighbours of a list: two cells that meet on a face hold the same solution, and where the discs of the two do not show it directly, a small cell around a point of the face does. Their certificates are smaller (centres of degree 2 or 6).
* `E3SQKP.TB_S1spZ_*` are 90 cells of a strip beside a surface.
* 54 are single cells.

Their boxes and start states are not kept in a table, therefore the finished texts are given. The packed texts lie beside this folder, sorted by name; below 100 MB in all (the certificate numbers do not fold up).

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing and starts nothing while it compiles; its imports are the chart and the kit of the test, all in the library.
