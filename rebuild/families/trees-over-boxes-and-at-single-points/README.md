# Trees of enclosures over boxes and at single points, twelve charts

    bash make.sh C143NRS2Y.Z0000 OUT          writes OUT/C143NRS2Y/Z0000.lean
    bash make.sh --names FILE OUT 32          all texts whose modules stand in FILE, one a line, on 32 processors
    bash make.sh --all OUT 32                 all texts

6,894 Lean files of 71 packages, 4.0 GB of text. The program computes 1,082,298 packed leaves of 554,696 trees again from one table of 27 MB, `data/trees.tsv.zst`, and puts them into texts with marks, `data/frames.tar.zst` (6 MB). It is the program of the folders `mass-boxes-in-twelve-charts` and `trees-over-144-boxes-in-two-masses`, with two charts (96 and 103) and two settings (`V` and `D`) more. Nothing outside this folder is read.

## What a file says

A box is a rectangle in two coordinates: the second mass m2, and the third mass m3 or a root of it. Middle and half width are whole numbers in units of 2^-60. Over the box a solution of a system of six polynomial equations in six complex unknowns is followed, one tree for each solution. The box is split into quarters, these again, until on every leaf one quadratic polynomial in the two coordinates for each unknown, an approximate inverse of the matrix of derivatives (constant, linear or quadratic) and six radii pass a Krawczyk test in whole numbers: over the leaf the system has exactly one solution within these radii of the polynomials. Leaves that touch have to agree on their common edge: the one enclosure lies inside the other.

A second test gives the reason why the solution is not wanted, by its number: 1 = the solution is real, and only solutions that are not real are in question; 2 = the square of the fifth mass is not real; 3 = its real part is not positive; 4, 5, 7 = a determinant is not zero (5: divided by the fifth mass; 7: without a power of a coordinate that is small in the box). In chart 103 (number 9) and in `C143NRCU`, `C143NRCV`, `C143NRCW`, `C143NRCX` and `C143NRS2Y` (test `LC7NK`) the kernel runs the Krawczyk test alone; the number in the leaf is not used there, and the exclusion follows in other files. The kernel repeats all of this on the numbers of the file.

More than half of the trees belong to single points: a file holds all solutions at one point on the common edge of two boxes (some files at two to five such points), half widths 0, each in a tree of one leaf with small radii. Such a point leads the solutions of the one box into those of the other.

| `names/` | files | trees | leaves in the files | charts | second coordinate |
|---|---|---|---|---|---|
| `points-between-boxes..` | 1,378 | 288,310 | 288,456 | 0, 1, 2, 3, 5 | m3 |
| `boxes-in-charts-0-to-5..` | 1,625 | 14,990 | 195,161 | 0, 1, 2, 3, 5 | m3 |
| `boxes-in-chart-71` | 1,769 | 244,145 | 465,273 | 71 | m3 |
| `boxes-in-charts-7-8-93-103..` | 1,123 | 7,168 | 86,839 | 7, 8, 93, 103 | m3 in 7, its square root in 8 and 93, its cube root in 103 |
| `boxes-in-chart-96..` | 199 | 42 | 22,354 | 96 | the cube root of m3 |
| `boxes-in-chart-55` | 800 | 41 | 24,215 | 55 | m3 |

A chart is a choice of the six unknowns. Some files at points (`C143NF1.LK..`, `C143NF2.LK..`, `C143NE2.LK..` and `LF..`, `C143NRC10DK.TLG..`, `HCR..`) also compare the solutions of the two boxes with those at the point; these parts of the texts stand in the frames as they are. `E4ESCB1C` tests single leaves of the trees of `E4ESCB1F` once more: the same leaves stand in both. The largest tree has 8,398 leaves in 36 files. 105 files hold no number of a leaf (`..-stored-texts`): they join the parts of such trees, or test again without a leaf (ten files of `E4ESCB1C`), or hold one general theorem (`C143NRE2S.TwinE2SV1`, `C143NRS.TwinCh3V1`).

## The table

`data/trees.tsv.zst`, a line for each tree: number, chart, box (middle and half width of the first coordinate, the same of the second), pattern, solution in the middle of the box (six complex numbers, ten digits), options. The pattern is the tree in the order of the walk: `S` = split (then lower left, lower right, upper left, upper right quarter), else one letter a leaf, `a` + 3 * number of the reason + class of the inverse (0 constant, 1 linear, 2 quadratic); `!` before a letter = the other of the two sets of radii that the program finds.

`data/frames.tar.zst` has the texts with a mark `@` in the place of each number; before the first token of a term stands `@tree:place;`, the number of the tree and the place of the term in it.

`program/strip_emit.c` solves the system in the middle of every quarter by Newton's method with 96 bits or more, starting from the parent, and computes polynomials, inverse and radii. The options say with which setting a tree was made; the head of `read_options` lists them. At single points the least radius is a part of the value (`V1e-11` to `V1e-7`, mostly), in chart 55 the radii have a lower bound (`F`). 2,949 trees have corrections `leaf.place:d` behind their setting: d is added to one number of a leaf, mostly to a radius or to a last digit of the inverse. 712 leaves at single points stand as numbers in the frames: there the first program had stopped Newton's method a little before the solution, and most numbers of the leaf differ.

## Where the numbers come from

The solutions were followed from known points by continuation. The patterns were found by a search: at every node one leaf was tried, and the box was split where a test failed. None of this enters the proof: Lean tests the numbers of every leaf in whole-number arithmetic, whoever made them.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, zstd, Python 3.13 and 3.14. Bounds are rounded by FLINT, so another version of it may change a last digit. The places where a product and a sum are rounded together are written as `fma`; `-ffp-contract=off` keeps a compiler from doing it elsewhere. A file needs its trees as a whole, because neighbouring leaves act on each other: most files take some seconds, the files of the largest trees some minutes. `--names` and `--all` compute every tree once; all files take some two processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1. Lean reads no other file while it compiles these texts.

## What was compared

All 6,894 files, written by the program of this folder on an AMD processor, were held against the list of Lean sources: each has its SHA-256, the 1,397 with a neutral head or comment before the words were changed. Their new sums stand in `data/new_sums.tsv`.

## What does not repeat to the byte

1,397 texts have a neutral head or neutral comments: words that mean nothing outside were taken out; the code and the number of lines are the same. `data/new_sums.tsv` has for each of them its module, the SHA-256 of the text as the program writes it, and the SHA-256 of the text that was compiled first. The other 5,497 texts are those that were compiled, to the byte.
