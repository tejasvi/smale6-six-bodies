# Closed tubes with two close bodies, as texts

These are texts, not a program: 17,418 Lean files of the package `FarE#C#` (# stands for a number), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each package with the list of its names in `names/`. They stand below `D3ASM1.LastThmR23` (input 33). The certificates themselves, the 12,842 files `FarE6C1.B70.<group>_c<n>`, are written by the folder `certificates-with-very-close-bodies`; here are the files that put them together (`_k`, `_G`, `KG..` and others).

## What a file says

* `FarE<n>C<n> (for instance FarE6C1.B70.BC55Aa1pG_0)`: 17,418 files. Everything a group needs of one closed tube with two close bodies.

The 12,842 files `FarE6C1.B70.<group>_k<n>` compare numbers with the certificates `FarE6C1.B70.<group>_c<n>` of the folder `certificates-with-very-close-bodies` and fit only their published bytes (tried over the digits of a processor without AVX-512: Lean refused 2 of 2). Write that folder where its `make.sh` ends with code 0.

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 1.4 GB plain, 0.34 GB packed, 19 KB a file. `TEXTS.tsv.zst` beside the packs names for every module the SHA-256 of its text and its pack.

Neutral comments: in 7 texts some words of a comment were taken out, no line more or less and nothing else; the table beside the packs has the SHA-256 of the texts as they are packed.

## Where the numbers come from

Where a file holds long integers, they were searched in floating point, rounded and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

The imported modules. Whether a kind reads a data file besides them was not looked at.

## Heads

The first comment of many files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
