# Regions of the far roots: owners and routes

These are texts, not a program: 4,161 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They are used in inputs 24 to 27, below the theorem of the module `G1NPA.TOP.UAV1`, and stand directly above the files of the folders `far-roots-cells` and `far-roots-whole-boxes`.

## What the files say

The corner `PM` of the space of masses and shapes is divided into about 18,000 regions, the leaves of a tree. In every region the number `U` is one of four roots of an equation: two near ones (N1, N2) and two far ones (F+, F-). A test with rectangles tells which.

* 3,376 files `NPPF1.RR..` and `NPPF1.R7..` to `NPPF1.R9..`, the owners. For a region and one far root they prove: wherever `U` passes the test of this root, one of the listed cells or whole boxes holds the parameters and `U`. `P` in the name stands for F+, `M` for F-, the digit for the part of the corner.
* 784 files `NPPF1.RTR..` and one `NPPF2RT..`, the routes. For a region they put the owners of all four roots together. As every cell excludes a configuration, there is none in the region. The names `pc`, `own`, `route` and `route_reg` are read by the files above.

Most files hold several regions, each in a namespace of its own (`NPPF1.R.` and the name of the region for the routes).

## Where they come from

Programs wrote them. They read the middle, the slope and the radius of the tube around `U` out of the files `UD` of the cells, compared them with the rectangles of the regions in exact fractions, and listed for each region the cells that meet it. The list depends on which cells were there when a file was written, and this was not recorded for every file. Therefore the texts themselves go out here.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
