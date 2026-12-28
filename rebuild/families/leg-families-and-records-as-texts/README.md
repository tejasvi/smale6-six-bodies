# leg-families-and-records-as-texts

2,118 modules of the package `C143CORNR` that belong to input 33. Their Lean texts go out as they are, in place of a program. `texts.list` has all names, `names/` the same names by kind, one list for each line of `MAP.tsv`; the last field there says what such a file proves.

They hold finished certificates along the legs of a path (records of certified tubes, families made of them, facts on their windows): every number that Lean checks stands in the texts or in the modules that they import. More than a dozen short programs wrote them out of the results of a search.

**Size.** 318 MB plain, .11 GB packed (all 2,118 files measured together).

**Compiling.** Lean reads and starts nothing else while it compiles such a file. The other modules of the package stand in the common library or, for input 20, in the folder corner-chart-certificates-as-texts.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 2,118 files 2,075 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
