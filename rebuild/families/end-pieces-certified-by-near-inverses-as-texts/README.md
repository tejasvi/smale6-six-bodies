# Certificates of end pieces with exact near-inverses, as texts

224,222 modules whose names begin with `P1B4H1.`; their Lean texts go out as they are, in place of a program. `texts.list` has all names,
one a line, sorted. The packs hold the texts by name, `TEXTS.tsv.zst` beside them says for each module its SHA-256 and its pack.

## What such a file says

The place where some bodies run off is cut into end pieces. The files `EPX` and `EPU` hold the certificate of one piece in parts: an
approximate zero, a near-inverse and radii as integers, and the tests on them. Two of these tests by the comments of their definitions:
`zinvOK`, an integer matrix `Z` certifies that the near-inverse `Y` is injective (the sum over b of |1 - Z Y| at (a, b) times the radius b
is below the radius a, exact), and `boxInclOK`, the box of the piece lies in the box of the certificate. All tests are computed by Lean's
kernel. The files `S0L` link a piece to a leaf of the neighbouring cover, `EPH`, `EPW`, `GAP`, `GAPS` and `GAPW` close single pieces.
The definitions and most of the general theorems were written by a person and stand in the library.

## Why texts and not a program

The programs that found the certificates were searches; the texts hold every number that Lean checks.

## Size

Packed side by side (sorted by name, zstd with a long window) the 224,222 texts take 1.46 GB, 7 KB a file; plain they are 8.8 GB, 39 KB a file.

## Versions and options

Lean 4.35.0 with the Mathlib of this release, options of the command line `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it
compiles such a file, and starts no program.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 224,251 files 29 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
