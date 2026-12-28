# Cells on the face of the slice, input 3

These are texts, not a program: 4,680 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below `RCSA1.Slice.FillLV16`. Together some 1.1 GB, packed about 60 MB (12.5 KB a file, measured on a pack of 4,828 files with 4,406 of these).

## What a file says

The face of the slice is cut into cells, boxes in three real parameters. `C1F<n>` is a root cell: the two neighbouring cells `n` and `n+1`, joined in the third parameter (a `P` behind the number only belongs to the name). `Q<k>` is one leaf of a root cell that was cut again, with a point of its own. Over a root cell the equations of class 1 have 480 families of solutions, 432 regular ones and 48 in the chart of the collapse. "Cell" below means such a root cell or leaf.

* `Defs` and `DefsP` hold the box of the cell, one rational point in it, and the same box in the coordinates of the chart.
* `G<k>`, `G<k>L<m>` and `L<m>` are regular solutions. Each lists the certified tubes that cover the cell (the tubes themselves are the files `SMT.*`, their windows the files `EKSL.Ev.*`), checks the tree of the cover, and joins the tubes to one isolated family `F` (`iso`; `val`: inside each tube it is the solution of that tube). `slot` is the record that the census takes, `atP0` and `atP0w` put its six coordinates at the chosen point into rectangles.
* `G<k>L<m>C` and `G<k>L<m>E<j>` are the same for a solution with several hundred tubes, cut into a file with the family and files with fifty window statements each.
* `KH<k>` are solutions of the collapse chart, in the same form.
* `ATP<k>` give the rectangles of 24 solutions at the point of one leaf, out of the families built over the whole cell.
* `FullFree` is the census of the two cells of a root cell (`hcen<n>U`): all 480 families and one comparison of rectangles at one point. `MemU` restates it in the form in which the slice is put together.

## Where the numbers come from

Programs wrote these files from tables of certified tubes: which tube covers which part of the cell, where neighbours meet, and the rectangles at the point. The proofs are tests in exact rational arithmetic, evaluated by the kernel (`decide +kernel`); nothing in a file is taken from floating point without such a test.

## Versions and what it costs

Lean 4.35.0 and Mathlib as for the whole proof. The largest `G` files need more than 25 GB of memory.

## What does not repeat

The head comments name the program that wrote the file and its maker; they are stored in the compiled files and were left as they are.
