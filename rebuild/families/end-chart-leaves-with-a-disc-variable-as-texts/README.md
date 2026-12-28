# Leaves of the end chart with one variable in the closed unit disc, as texts

249,256 modules whose names begin with `S0L1WN.`; their Lean texts go out as they are, in place of a program. `texts.list` has all names,
one a line, sorted. The packs hold the texts by name, `TEXTS.tsv.zst` beside them says for each module its SHA-256 and its pack.

## What such a file says

The cover of an end chart is cut into leaves. A leaf file (`P1`) holds the integers of one certificate: box, approximate zero, near-inverse
and radii. Lean's kernel computes the test `checkLeaf` on them. By the comment of its definition it is a contraction test in the form with
absolute values (Krawczyk) on the box of parameters times the closed unit disc of one more complex variable, together with a bound that
holds on the box and the exclusion of its boundary. The files `L6`, `R6` and `R1` hold neighbouring leaves against each other in integers
(`ptRaw`: one leaf against another at one point of each of the two discs). The single files at the top of the package put the tables
together. The definitions and the general theorems of the package were written by a person and stand in the library.

## Why texts and not a program

The programs that found the certificates were searches; what they left is these integers, and the texts hold every number that Lean checks.

## Size

Packed side by side (sorted by name, zstd with a long window) the 249,256 texts take 1.92 GB, 8 KB a file; plain they are 6.8 GB, 27 KB a file.

## Neutral head

In 8 texts an inner word in a comment was taken out; the number of lines is the same, and nothing else of them is changed.

## Versions and options

Lean 4.35.0 with the Mathlib of this release, options of the command line `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it
compiles such a file, and starts no program.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 249,263 files 27,749 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
