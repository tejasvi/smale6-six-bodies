# Small families, given as texts

81,695 Lean files: 33 families, and what stands beside the boxes of one more (`SmP1`, whose boxes come from the program in the folder `boxes-along-1800-curves-of-zeros`). They were written by many small programs over several weeks; most are short, so they are given as they are and not as programs. `MAP.tsv` has one line for each family: the first part of its names, how many files, the theorem that uses them and what such a file says. `texts.list` has all names (four files of the family `S1`, `S1_1`, `S1_2`, `S1_7` and `S1_8`, stand in the library and not here; 712 more, which read a slab of numbers each, in the folder `checks-with-one-number-slab-each`), `names/S1_S3_S80_without_slabs.txt` and `names/SmP1_beside_its_boxes.txt` those of the two lines that name a list.

## What the words of the map mean

The last field of `MAP.tsv` says what the files of a family say. It was counted over all texts: where a family has files of several kinds, each larger kind stands there, most of them with its number.

**Cells.** Some families say how solutions can run off, that is, how an unknown or a mass tends to zero or to infinity. Take the logarithms of the absolute values of all unknowns and of the parameter as one vector. A cell is a cone of such vectors, spanned by a few rays with whole coordinates; it has a level. That a cell holds means: solutions whose vectors lie near the cone lie near cells of a lower level, or near one of the listed rays or cones, or the parameter stays bounded. When the listed cells cover everything and each of them holds, there is one bound for all solutions: the logarithm of the parameter is bounded by it, or the vector lies within it of a listed ray or cone. Other files treat these last places.

## Where the texts are

In the packs of texts that carry the name of this folder, sorted by name, packed with `zstd --long=27`; the table beside them gives for every file its SHA-256 and its pack. The path of a file is its module name with `/` in place of the dots and `.lean` at the end.

## How the files were compiled

Lean 4.35.0, Mathlib at commit 56a005855ea1. Where the fifth field of `MAP.tsv` names an option, the files (or a part of them) were compiled with it.

## Neutral head

Some texts named a folder of the machine on which they were written, most of them in a comment. This is replaced; the number of lines is the same. Where the comment stands in the compiled file (`/-- .. -/` or `/-! .. -/`), the compiled file differs from ours in the letters of this comment.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files of these families that read tables of numbers stand in the folders `exact-products-with-number-tables` and `checks-with-one-number-slab-each`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 81,695 files 57,810 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
