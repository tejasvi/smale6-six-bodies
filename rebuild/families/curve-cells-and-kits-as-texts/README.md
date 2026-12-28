# Cells of the curve charts and small kits: as texts

72,959 modules whose Lean texts go out as they are, in place of a program. `texts.list` has all names, `names/` the same names by package, one list for each line of `MAP.tsv`.

What they are: modules that exclude solutions over boxes (cells), the data for them, and small modules that join them; the last field of `MAP.tsv` says it for each package. They were written by many small programs, some forty kinds of files by several hands, some of them by hand; a single program for them does not exist.

293 further modules of the same packages stand in the common library and are not listed here.

## Size

Measured on 15,161 of them, out of eight packs: 24 KB a file packed by itself. The kinds differ widely: most have 1 to 5 KB; the large ones are `RCF3H1H1.NP..` (70 KB), `RCF3H1H..TZL..` (65 KB), `RCF3H1H2.K..` (60 KB) and `RCF3H1H2.KL..` (23 KB). All together about 1 to 1.7 GB packed; this is an estimate, the other 57,798 files were not measured.

## Compiling

Lean 4.35.0. The options of these files were not collected; `MAP.tsv` has the usual ones with a question mark.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 72,959 files 51,779 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
