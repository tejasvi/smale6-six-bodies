# Boxes in two masses, twelve charts: trees of enclosures

    bash make.sh C143C3D.MD3_00P0 OUT      writes OUT/C143C3D/MD3_00P0.lean

55,922 Lean files of six packages, 9,901 boxes, 22 GB of text. The program computes the 5,282,768 leaves of their trees again from one table of 0.9 MB; the layout of two packages follows a rule, that of the four others stands in `data/<package>.tar.zst` as texts with a mark in the place of every leaf (7 MB). `make.sh` compiles `program/strip_emit.c` at the first call and reads nothing outside this folder. It needs a C compiler, FLINT 3, GMP, the command `zstd` and Python 3.

## What a box says

A box is a rectangle in two coordinates: the second mass `m2`, and the third mass `m3` or a root of it (table below). The other masses are fixed by the normalisation of the statement above. Middle and half width are whole numbers in units of 2^-60. Over the box solutions of a system of six polynomial equations in six complex unknowns are followed, one tree for each of them. The box is split into quarters, these again, until on every leaf one quadratic polynomial in the two coordinates for each unknown, an approximate inverse of the Jacobian (constant, linear or quadratic) and six radii pass a Krawczyk test in whole numbers: over the leaf the system has exactly one solution within these radii of the polynomials. A second test excludes this solution, for the reason that its kill code names (1 to 5); leaves of code 9, most of `C143E4HU`, have no second test. Leaves that touch have to agree on their common edge: the one enclosure lies inside the other.

The kernel repeats all of this. In `C143C3D`, `C143CC` and `C143E4HU` a box ends with `boxTrees_ok : boxTrees.all (checkSheetTreeG LC m2 h2 m3 h3) = true`, where `LC` is the test of a leaf in the chart of the box; in `C143CH3` with `boxTrees_ok : checkAllSheetTrees m2 h2 m3 h3 boxTrees = true`; in `T26G5H` and `T26G5I` with `g5Trees_ok`, stated as in the first case. A file name with a piece behind the name of the box (`P<k>`, `Q<n>`, `S<n>_r<path>`, `T<n>`, `T<n>_r<path>`, `T<n>P<path>`) holds a part of the trees or the upper nodes of one tree.

| package | files | boxes | charts | second coordinate |
|---|---|---|---|---|
| `C143C3D` | 18,327 | 222 | 7, 8 | m3 in chart 7, its square root in chart 8 |
| `C143CC` | 13,479 | 95 | 7, 71, 8, 92, 93, 97, 98 | m3 in 7 and 71, its square root in 8 and 93, its cube root in 92, 97 and 98 |
| `C143CH3` | 10,138 | 9,414 | 0, 3 | m3 |
| `C143E4HU` | 7,519 | 90 | 101, 102 | the square root of m3 in 101, its cube root in 102 |
| `T26G5H` | 3,063 | 30 | 55 | m3 |
| `T26G5I` | 3,396 | 50 | 55 | m3 |

A chart is a choice of the six unknowns. Charts 92, 97 and 98 have the same equations and tests written in different ways.

254 files of `C143CH3`, `CH3G4c03Q..` and `CH3G4c04Q..`, hold no trees. They show for these two boxes (`cover1EP1pos`) that the enclosures of the trees hold all points near the limit points of one kind over the box.

## The table

`data/trees.tsv.zst`: a line `B` for each box (package, name, chart, middle and half width in both coordinates, form of the text, leaves a part file; the last two are 0 where the text stands in an archive), under it a line `T` for each tree: its number, its pattern, the solution in the middle of the box (six complex numbers, ten digits) and options. The pattern is the tree in the order of the walk: `S` = split (then lower left, lower right, upper left, upper right quarter), else one letter a leaf, `a` + 3 * kill code + class of the inverse (0 constant, 1 linear, 2 quadratic); `!` before a letter = the other of the two radii that the program finds.

`strip_emit` solves the system in the middle of every quarter by Newton's method with 96 bits or more, starting from the parent, and computes polynomials, inverse and radii. The options say with which setting a tree was made (limits, factors and least radii), and give single numbers that came out otherwise in the first computation; the head of `read_options` in `program/strip_emit.c` lists them.

    bash make.sh MODULE OUT                                                 one file
    STRIP_EMIT=/path/strip_emit python3 program/make_text.py --box MODULE OUT    all files of its box
    python3 program/make_text.py --list                                     names of all files

## Where the numbers come from

The solutions were followed from known points by continuation. The patterns were found by a search: at every node one leaf was tried, and the box was split where a test failed. A solution whose imaginary parts are written as `1e-20` is real, but was computed as a complex one.

None of this enters the proof: Lean tests the numbers of every leaf in whole-number arithmetic, whoever made them.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, zstd and Python 3.13 and 3.14. Bounds are rounded by FLINT, so another version of it may change a last digit. The places where a product and a sum are rounded together are written as `fma`; `-ffp-contract=off` keeps a compiler from doing it elsewhere. A processor without fused multiply-add (before about 2013) has not been tried. 5 to 25 milliseconds a leaf. A file needs its trees as a whole, because neighbouring leaves act on each other: most files take some seconds, the files of the largest trees (30,000 leaves) up to a quarter of an hour; `--box` computes every tree of a box only once. Lean 4.35.0, Mathlib at commit 56a005855ea1. Lean reads no other file while it compiles these texts.

## What was compared

Every one of the 55,922 files, written by the program of this folder, has the SHA-256 of the list of Lean sources (AMD processors, fourth generation). 1,721 files of 151 boxes, drawn by lot from all charts but 97 and 98, were written on an Intel processor too, with the same sums.

## What does not repeat to the byte

Nothing.
