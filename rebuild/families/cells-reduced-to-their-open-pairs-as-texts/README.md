# Cells reduced to their open pairs, as texts

These are texts, not a program: 2,755 Lean files of the packages `FCC#A#DL`, `FCC#A#DL#` (# stands for a number), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each package with the list of its names in `names/`. They stand below `HREST.ClosedAllV1` (input 3).

## What a file says

* `FCC<n>A<n>DL (for instance FCC2A0DL.C0_1)`: 2,067 files. For one cell: a statement about all certificates of two lists and both lifts of each is reduced to a short list of pairs that stay open (theorem cellL, or one step of it).
* `FCC<n>A<n>DL<n> (for instance FCC2A0DL7.C30_51)`: 688 files. For one cell: a statement about all certificates of two lists and both lifts of each is reduced to a short list of pairs that stay open (theorem cellL, or one step of it).

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 1.4 GB plain, 28 MB packed, 10 KB a file. `TEXTS.tsv.zst` beside the packs names for every module the SHA-256 of its text and its pack.

## Where the numbers come from

Where a file holds long integers, they were searched in floating point, rounded and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

The imported modules. Whether a kind reads a data file besides them was not looked at.

## Heads

The first comment of many files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
