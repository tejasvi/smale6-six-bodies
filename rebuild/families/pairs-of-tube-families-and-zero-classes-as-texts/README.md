# Pairs of tube families on a cell, and classes of solutions through zero: as texts

12297 Lean files of the inputs 24 to 27 in two families, all names in `texts.list`, one line for every kind in `MAP.tsv`:

* `N3ZR` (11460 files). One file belongs to one box of the covering near the neck. Its root record encloses the root over this box by a tube with polynomial centres; the file holds the classes of solutions that pass through x = 0 (names ending in `hx`) or y = 0 (`hy`). For each class it gives the tube with its polynomial centres, the hull, and the facts with which the files above exclude the class. The kernel checks them (`by decide +kernel`); the result is theorem `z_<number of the class>`, and the list `zblks` hands all classes of the file to the files above.
* `K1PT` (837 files). For a cell of the chart coordinates and one group of far roots there are two families of tubes. The files show that the two families, cut down to the zeros of their tubes, hold no common solution, nor one a solution whose sign partner lies in the other: theorem `cross` in the file that bears the name of the cell alone. Two boxes without a common point are told apart by one coordinate; two boxes with a common point are decided at one rational point. The other files of a cell are its steps: the cut families, the rational points, the tubes at these points, the pairs of boxes, the parts.

The 120 files of `K1PT` with the general theorems and the closing piece of each cell stand in the library, not here.

## Where they come from

Short programs printed the texts out of tables that an earlier numerical search had made (boxes, polynomial centres, radii); the proof is the check inside each file. The texts are small, so they go out as they are.

## Size

Measured on all files, sorted by name and packed with a long window (zstd -19 --long=27): `K1PT` 3.3 KB a file (121 KB plain in the middle, the largest 819 KB), `N3ZR` 26.4 KB a file (59 KB plain in the middle, the largest 298 KB). One pack holds all 12297 texts: 305 MB, plain 893 MB. Every text was held against its SHA-256 before it was packed and again when the pack was read back.

## Compiling

Lean 4.35.0. The files read no data file and start no program; they need only the modules that they import. Every text ends with `#print axioms` for its theorems.

## Stored heads

The first comment of a text (`/-! .. -/`) names the program that printed it and, for `N3ZR`, the record of the box with the first 16 digits of its checksum. The compiled file holds the same comment.
