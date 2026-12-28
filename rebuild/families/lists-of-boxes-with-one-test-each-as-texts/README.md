# Lists of boxes with one test each, as texts

These are texts, not a program: 61,982 Lean files of the package `HA1`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has the one line for them. They stand below `AnnBand.HpFaceAHFinalV1` (input 35).

A face of the parameter space is cut into a long list of small boxes. A file holds one stretch of the list, and the kernel computes one test on every box of the stretch; the files `G..` and `A` put the stretches together.

## What a file says

* `HA<n> (for instance HA1.AcLocL3)`: 61,982 files. One stretch of a list of small boxes: the kernel computes one test on every box of the stretch and it answers yes; files G.. and A put the stretches together.

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 11.6 GB plain, 1.85 GB packed, 30 KB a file. `TEXTS.tsv.zst` beside the packs names for every module the SHA-256 of its text and its pack.

Neutral comments: in 2,215 texts some words of a comment were taken out, no line more or less and nothing else; the table beside the packs has the SHA-256 of the texts as they are packed.

## Where the numbers come from

Where a file holds long integers, they were searched in floating point, rounded and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

The imported modules. Whether a kind reads a data file besides them was not looked at.

## Heads

The first comment of many files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
