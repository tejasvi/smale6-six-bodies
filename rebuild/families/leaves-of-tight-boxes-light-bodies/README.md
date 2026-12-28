# Leaves of tight boxes, light bodies

These are texts, not a program: 369 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. They stand below input 3, by way of the files `FC1RPG.*`.

A file holds up to 40 tight boxes of a close pair, one namespace for each. For a box and each of seven overlapping pieces of the range of `s` the theorem `S<k>.kill` has the closing statement `RG.RestBoxKillAll`: every end of a curve of solutions whose limit point lies there satisfies the condition `Red9At` that the last step wants, apart from three special kinds that other files treat. The tests are integer arithmetic in Lean's kernel.

## Why texts

The program that wrote them subdivides each box in floating point until the integer tests pass. The numbers it found stand in the texts; a new search might find others.

## Size

453 MB, packed with zstd 75 MB, 204 KB a file.

## Compiling

`lean --threads=1 -DmaxHeartbeats=0 -DElab.async=false -R <root of the texts> -o X.olean X.lean`, Lean 4.35.0, Mathlib at commit 56a005855ea1. Such a file reads only the files that it imports and starts no other program.
