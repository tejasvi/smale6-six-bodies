# Own-root records of the cells of the neck boxes, as texts

14,030 Lean files of the family `N3BOwnR`, 102 GB of text (3.5 MB in the middle, the largest 189 MB), 38.6 GB in 24 packs (`zstd -16 --long=27`): they hold long certified numbers and shrink by a factor of 2.6 only. They are used by the theorem `NPSOWN1.NPSClosedV1` (inputs 24 to 27) on one region of the parameters.

`texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for the family.

## Two ways to these files

The program in the folder `own-root-records-of-the-neck-cells` writes the same files again out of 2.3 MB of tables. It has done so for some 400 of them, on AMD and Intel processors, and every one has the published SHA-256. A faster form of the program, which is not in the package, has written all 14,030, every one with the published SHA-256. Because the program in the package was not run over all of them, the texts go out as well. The 12 other files of the family, from an earlier list of boxes, stand as texts in the folder of the program.

## What a file says

A box is a range for three parameters (s, A, Tau). Two equations have four roots (u2, u3) there; over each root five more equations have 120 solutions (x, y, h12, h13, h23). Where a tube around such a solution over the whole box is too wide, the box is cut in half k times in each direction, and smaller tubes are made for some of the parts, the **cells**.

A file belongs to one box and one root and holds the records of some of its cells, one namespace for each: `k2_0_3_1__o6w` is a record for the cell (0, 3, 1) of the box cut twice in each direction. A record has a tube around the root over this cell alone, with its certificate (`own_ok`, `hrC : N3BQ.RootCert`), a tube around each solution named, with its test (`cls_0`, `cls_1`, ..), and for each two tubes the test that they are disjoint (`row_0`, ..); `crec_ok` puts these together. The README of `own-root-records-of-the-neck-cells` explains every name in the files and the names of the files themselves.

That the solutions in these tubes are excluded is shown in `own-root-records-kill-tests-as-texts`, and that the root of a cell is the root of the whole box in `links-of-own-root-records`.

## Compiling

Our files were compiled with one thread and `-DElab.async=false`. On 160 files of harder boxes one file took 20 minutes in the middle and up to 16 GiB of memory. Lean reads no other files while it compiles them, only the imported modules `D3PTMN3BRec_v1`, `N3BComposeV1`, `N3BChildRecDefsV1`, `N3BRec10DefsV1` and `N3BRootQV1`.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it at the time. These lines stay as they are, so every text has the published SHA-256.
