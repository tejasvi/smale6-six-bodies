# Boxes in two masses: trees of enclosures

828,077 Lean files, 36,407 boxes. The program writes 827,498 of them again byte for byte from one table of 9 MB; the texts themselves would be 1.1 TB. The other 579 files are short and stand here as texts.

## What a box says

A box is a rectangle in the two masses `m2`, `m3` (`m1 = 1`; the mass `m5` follows from the solution). Over the box the solutions of a system of six polynomial equations in six complex unknowns are followed. For each solution there is a tree: the box is split into quarters, these again, until on every leaf one quadratic polynomial in the masses for each unknown, an approximate inverse of the Jacobian (constant, linear or quadratic in the masses) and six radii pass a Krawczyk test in integer arithmetic, and a second test shows one of four things (kill code): 1 the enclosed solution is real, and only solutions that are not real are in question here; 2 the square of its mass `m5` is not real; 3 the real part of that square is not positive; 4 a determinant (`detMs`) is not 0. Leaves that touch have to agree on their common edge. The kernel repeats all of this: `boxTrees_ok : boxTrees.all (checkSheetTreeG LC m2 h2 m3 h3) = true`, box and widths in units of 2^-60.

Files of the box `B`: `MB` (all trees), `MBP<k>` (part files with at most 160 or 640 leaves), `MBQ<n>` (upper nodes of tree `n`, if it is larger than a part file).

## The table

`data/boxes.tsv.zst`: a line `B` for each box (package, name, chart, middle and half width in both masses, form of the test, leaves a part file), under it a line `T` for each tree: its number, its pattern and the solution in the middle of the box (six complex numbers, ten digits). The pattern is the tree in the order of the walk: `S` = split, else one letter a leaf, `a` + 3 * kill code + class of the inverse (0 constant, 1 linear, 2 quadratic). The six radii of a leaf come out of two passes: those of the first where its contraction is below .97, else those of the second, computed out of the first. A `!` before the letter: this leaf has the other ones. The marks have one reason: in a part of the trees the search took the second pass already where the contraction was .52 or more (constant inverse), .60 or more (linear or quadratic). After that the radii of neighbours are enlarged until they agree on their common edges.

A line `R` under a tree: the number of a leaf in the order of the pattern, and its six radii in units of 2^-60, set after the step over the edges. 1809 leaves in 10 trees have such a line; there the marks alone do not give the radii.

`program/strip_emit.c` solves the system in the middle of every quarter by Newton's method with 128 bits and more, starting from the parent, and computes polynomials, inverse and radii; `program/strip_print.py` writes the Lean texts; `program/make_box.py` joins both.

    bash make.sh MODULE OUT                                 one file
    bash make_many.sh NAMES OUT [N]                         all files that are named in the file NAMES (one module a line), on N processes
    python3 -I -B program/make_box.py --box MODULE OUT      all files of its box
    python3 -I -B program/make_box.py --list                all boxes with the number of their files

`make.sh` and `make_many.sh` compile `strip_emit` once (gcc, FLINT 3, GMP); `zstd` has to be there. For more than a few files call `make_many.sh`: it computes every tree once for all files that need it, and up to 513 files hang on one tree.

## Where the numbers come from

The solutions were followed from a known point by continuation. The patterns were found by a search: at every node the program first tries one leaf and splits if a test fails. With `-` in place of a pattern `strip_emit` searches again (down to depth 8); it may then find another tree, which proves the same statement about the same box.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, Python 3.14, and compared on processors of AMD and of Intel. The same bytes came out with the packages of Debian 13 (gcc 14.2, FLINT 3.1.3, GMP 6.3.0, Python 3.13.5; more than 11,000 files tried). The compiler setting `-march=x86-64-v3` (AVX2 and fused multiply-add) belongs to it: some decisions are taken in double precision, and another setting may turn one of them. About 2 to 6 milliseconds a leaf; a part file with 640 leaves takes some seconds if its trees are small; a part of a very large tree needs the whole tree (up to 65,536 leaves, three to seven minutes). `Q` files and box files take no time at all. All files together take some 350 processor hours with `make_many.sh`; one call of `make.sh` for each file would take 37 times as long. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

Every leaf: all 256,769,245 leaves of the 91,954 trees were computed by this program and held against checksums of the packed numbers in the Lean sources (one checksum for each group of leaves that stands in one definition); all agree. The names of the files of all 36,407 boxes agree with the list of the sources, and the 579 given texts have their sums. Every file: the program wrote all 828,077 files again, on two kinds of processors; each has the SHA-256 of the list.

## What does not repeat to the byte

Nothing known. 579 files are not made from the table but stand in `data/given.tar.zst`: 109 upper files `..Q<n>` that were cut by hand into 436 pieces `..Q<n>s<k>`, these pieces, and 34 files of the boxes `..N`. `make_box.py` takes them from there.
