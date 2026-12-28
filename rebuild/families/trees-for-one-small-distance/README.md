# Trees of boxes where one distance is small

These are texts, not a program: 183,220 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `HREST.ClosedAllV1`.

Packed they take about 0.85 KB a file (measured on 4,950 of them), about 0.2 GB together.

## What a file says

There is one fixed calculation: a list of steps with complex numbers that starts from a few real numbers and some constants. A list of conditions belongs to it. A tree file (`..S<n>C`) holds the constants of one item, a box, and a tree over that box: at a leaf the calculation is made with intervals and one of the conditions of every clause is seen to hold; at a node the box is halved. The kernel computes the tree. Theorem `root` says: at every point of the box the conditions hold. One file holds the same tree for up to six views (six labels), where the calculation is made once.

The file `..M` of an item puts its trees together (both signs of a distance, all sheets): theorem `item`.

The other 871 files: 690 files `..S<n>G` and `..S<n>T` with theorem `exclML`, which says for one sheet of an item that no point of the chart with the stated signs has its numbers in the box; 115 files `..I` and `..J` with theorem `item`, as in the files `..M`; and 66 files with the calculation as a list, its meaning, the checker and its proof, and what joins the items.

## Where the numbers come from

They were searched. A program cuts the box until every leaf passes the same integer test that Lean makes, and writes the text. The files repeat most of their lines, which is why they pack so well.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
