# Tiles where a solution becomes singular: discs with a complex centre, and tubes along it

These are texts, not a program: 151,647 Lean files of the packages `MmzT` and `MmsT`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. The 80,976 files of `MmzT` whose names begin with `MmzT_z` (5,784 tiles) can also be written by the program in the folder `tiles-with-a-complex-centre`; for the other 663 tiles of `MmzT` (11,271 files, `MmzT_p..` and `MmzT_y..`) and for all of `MmsT` this package has the texts only. Packed they take about 2.5 GB together, some 15 to 30 KB for a file with tests, less than 1 KB for the closing files (measured on 960 neighbouring files).

## What a file says

The two free masses run through a small box; `m25p13` in a name is its number in both directions, `m` in front of a number: minus. T runs through an interval, the first unknown through a disc. The plain tiles of the covering fail where the disc has to go around a point at which a solution becomes singular.

* `MmzT_..`: the disc of the first unknown has a complex centre. `<tile>_base`: the constants; `<tile>_x0`, `_x1`, ..: the classes of solutions, a few in each file, each with an integer test; `<tile>`: the closing theorem `closed`: no solution of the kind that the theorem has to exclude lies in the tile;
* `MmsT_..`: a tile in coordinates along the singular place. `_base`, `_x0`, .. as above (theorems `c_t0`, `c_t1`, ..: the tube of one class); `<tile>c`, `<tile>c0`, ..: classes certified by an ordinary disc; `<tile>`: all classes together (`cls`).

Every test is integer arithmetic, checked by the kernel (`decide +kernel`).

## Where the numbers come from

They were searched: a program follows the solutions in floating point numbers, chooses centre and radius of the disc, fits polynomials to every class, and halves the tile when an integer test fails.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 151,647 files 70,671 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
