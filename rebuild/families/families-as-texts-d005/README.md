# Small families as texts

33,114 Lean files in 2 families, all names in `texts.list`; in the first column of the table a `#` stands for any number. They were printed by programs out of tables of numbers that a search had found; as texts they are small, so they go out as they are.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `C#RX` | 11,978 | 17 | one piece of a cover: there is a tree of squares on which the kernel's test pieceOKGt answers yes |
| `C#V#H#B` | 21,136 | 28 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 14 pieceOKGt (the covering check of one piece with its tree), 2 treeOK (the tree of a covering check), 1 allEqB2 (the pieces written out are the ones of the packed list), 1 colOK (one column of a certificate), 1 pieceAllRN (the whole check of one piece, read out of one long number); a statement: 1 CovBMOn; 1 of other sorts |

## Size

The texts were not measured. The compiled files hold the same numbers and pack to 0.8 GB together; the texts are expected to stay below that.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which files the finished proof uses, and by way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment; it names at most the program that printed the text.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 33,114 files 31,916 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
