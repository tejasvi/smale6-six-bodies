# Far records closed on rotated boxes, as texts

161,867 modules whose names begin with `HFB.`; their Lean texts go out as they are, in place of a program. `texts.list` has all names,
one a line, sorted. The packs hold the texts by name, `TEXTS.tsv.zst` beside them says for each module its SHA-256 and its pack.

## What such a file says

A record describes one branch of solutions over a small box far out, where one edge of the configuration carries heavy masses. Each
record has two files. The first (`E`) computes with Taylor polynomials over the cells of a rotated box: theorems `s1_0`, `s1_1`, .. say that
all numbers of a straight-line program lie in the discs that the file names. The second (`G`) closes the record out of these discs; its
theorem `killHv` says `RestBoxKillAll` of the rotated box inside the window with a heavy edge, for points of the sign class "Mono" (`GaugeMonoR`). The definition: `RestBoxKillAll B` says that
for all masses m0 .. m5 and every end of a family of solutions over them whose point lies in B, and that has none of three special shapes
(each of them named in the definition), `Red9At` holds: for positive masses nine statements about the masses, the energy of the block and the
entries beside it. The files `WO` cover one leaf of a larger cover with the boxes
of its records. The general theorems were written by a person and stand in the library.

## Why texts and not a program

A program printed them out of the records of a search, some 15 seconds of computing for a file. The texts are small, some 7 KB packed
for a file, and they hold every number that Lean checks.

## Size

Packed side by side (sorted by name, zstd with a long window) the 161,867 texts take 1.02 GB, 6 KB a file; plain they are 7.7 GB, 48 KB a
file.

## Neutral head

In 870 texts (the files `WO`) a folder name in the head comment was taken out; the number of lines is the same. So these texts have another
SHA-256 than the list of the proof, and the compiled file differs in this stored comment only: every constant, statement and proof is the same.

## Versions and options

Lean 4.35.0 with the Mathlib of this release, options of the command line `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it
compiles such a file, and starts no program.
