# Pairs on regions: the closing theorems, and the boxes of the cells

These are texts, not a program: 1,958 Lean files. `texts.list` names them.

* `GKQB.<block>.B<k>`, 1,914 files. The folder `pairs-that-come-close` writes the certificates of pairs of solutions over regions of a cell (`GP3F.QRP.<pair>`). A file here closes up to 16 such pairs: `GKQ.<pair>.h` goes through the boxes of the region and names for every place the theorem of a kill file (`GKK`, `GKM`) that covers it, and `GKQ.<pair>.clz` says that every block of the pair over its region lies in the set `HDFIN.KW two`, that is: no end of a curve of solutions of this class with m0/20 <= m4 <= m0 has such a block. Three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) are left out; other files treat them.
* `GP3F.CB.c<cell>`, `GP3F.CBW.c<cell>`, 44 files with one definition each: the box of a cell in three parameters.

Why texts: the program that wrote the closing files looked every place up in an index of all kill files. The index is larger than the files, and each file holds what was found.

Lean 4.35.0. Packed below 12 MB together.
