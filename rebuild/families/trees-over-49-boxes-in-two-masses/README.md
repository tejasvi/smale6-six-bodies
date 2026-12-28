# Trees of enclosures over 49 more boxes in two masses

    bash make.sh C143NRCOV.BT.E049UP3 OUT        writes OUT/C143NRCOV/BT/E049UP3.lean
    bash make.sh --box BTA.G022001 OUT           all files of one box
    bash make.sh --all OUT 32                    all files, 32 processes

2,329 Lean files, 49 boxes, 0.5 GB of text. The program computes 136,330 leaves of 9,190 trees again from one table of 0.6 MB, `data/trees.tsv.zst`, and puts them into texts with marks, `data/frames.tar.zst` (0.4 MB). It is the program of `trees-over-144-boxes-in-two-masses` with other data. Nothing outside this folder is read.

## What a box says

A box is a rectangle in the second and the third mass, m2 and m3. Middle and half width are whole numbers in units of 2^-60. Over the box solutions of a system of six polynomial equations in six complex unknowns are followed, one tree for each of them. A leaf holds for each unknown one quadratic polynomial in m2 and m3, an approximate inverse of the matrix of derivatives (constant, linear or quadratic) and six radii; a Krawczyk test in whole numbers shows that the system has exactly one solution within the radii of the polynomials over the leaf. Where the test fails for the whole box, the box is split into quarters, and these again. Leaves that touch have to agree on their common edge: the one enclosure lies inside the other.

A second test gives the reason why the solution is not wanted, by its number: 1 = the solution is real; 2 = the square of the fifth mass is not real; 3 = its real part is not positive; 4, 5, 7 = a determinant is not zero (5: divided by the fifth mass; 7: without a power of a coordinate that is small in the box; 8, in the boxes E049U and E050S1W only: a determinant in chart 1 without weights).

A box ends with `boxTrees_ok : checkAllSheetTreesX tm2h_killProd m2 h2 m3 h3 boxTrees = true`: every tree of the box passes all of this. A file `<box>P<k>` holds a part of the trees, `<box>P<k>S<n>` a part of one large tree, `<box>` puts the parts together.

A chart is a choice of the six unknowns, with p2, p3, w2, q12, q13, q23 for those of chart 0:

| chart | unknowns | trees |
|---|---|---|
| 0 | p2, p3, w2, q12, q13, q23 | 8,127 |
| 1 | p2, p3, w2, q12, q13 / p3, q23 / p3 | 336 |
| 2 | p2, p3, w2, q12 / p2, q13, q23 / p2 | 303 |
| 3 | 1 / p2, p2 / p3, w2, q12, q13, q23 / p2 | 424 |

## The table

`data/trees.tsv.zst`: a line `B` for each box (name, middle and half width in m2, the same in m3), under it a line `T` for each tree: number, chart, pattern, solution in the middle of the box (six complex numbers, ten digits), corrections. The pattern is the tree in the order of the walk: `S` = split (then lower left, lower right, upper left, upper right quarter), else one letter a leaf, `a` + 3 * number of the reason + class of the inverse (0 constant, 1 linear, 2 quadratic); `!` before a letter = the other of the two sets of radii that the program finds. A correction `leaf.place:d` adds d to one number of a leaf; no tree here has one.

`program/strip_emit.c` solves the system in the middle of every quarter by Newton's method with 96 bits or more, starting from the parent, and computes polynomials, inverse and radii. `program/make_text.py` puts them in.

Two trees, one of E049U and one of E050S1W, 64 leaves each with reason 8, were found by another program with rounding of its own; their leaves stand as numbers in the texts.

## Where the numbers come from

The solutions were followed from known points by continuation; the patterns were found by a search: at every node one leaf was tried, and the box was split where a test failed. None of this enters the proof: Lean tests the numbers of every leaf in whole-number arithmetic, whoever made them.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, zstd, Python 3.13 and 3.14. Bounds are rounded by FLINT, so another version of it may change a last digit; FLINT 3.1.3, the one of Debian 13, gave all 2,329 files alike. The places where a product and a sum are rounded together are written as `fma`; `-ffp-contract=off` keeps a compiler from doing it elsewhere. A file takes a second to about a minute, all files about one processor hour. Lean 4.35.0, Mathlib at commit 56a005855ea1. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 2,329 files, written by the program of this folder on an AMD processor, has the SHA-256 of the list of Lean sources. The same program wrote the files of the other folder alike on AMD and Intel processors.

## What does not repeat to the byte

Nothing.
