# Joins and tiles of the fold rows

These are texts, not a program: 25,098 Lean files of the packages `HDP1` and `W0AB`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `X12HD.Dg39_3a521155`. The files of the same packages that hold numbers in bulk are written by two programs of this release: `kills-over-certified-boxes` (`HDP1.KD`) and `certificates-of-the-fold-rows` (`W0AB.T0K`, `T0K5`, `C0K`, `K`).

Packed they take about 24 KB a file (measured on 25,098 of them), about .61 GB together.

## What a file says

* `HDP1.KP.<root>`: for one root, or one pair of roots, the results for all its certificates are put together over the cover of its region: every block there is dead (`RCLOC.BlockDead`: with the relations of the problem its ratio m5/m1 is not a positive real number) or lies in one of the sets of a list, which other files close.
* `W0AB.T0S.R<row>`, `W0AB.T0P.R<row>P<n>`, `W0AB.T0.R<row>`: a row of the fold that begins at t = 0. The first has the box of the row and the certificates that all pieces share, the second one piece with its tiles, the third puts the pieces together.
* `W0AB.C0R`, `C0C`, `C0T`, `C0W`, `R` and the like: the same for the cells beside the seam and in the band.
* the files without a second dot, and the small `HDP1` files, are the library: charts as lists of steps, the checks and their proofs, the tiles.

## Where the numbers come from

The tiles were found by programs that halve a box until every tile holds enough certificates; the certificates are the ones of the two programs named above.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 25,098 files 25,066 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
