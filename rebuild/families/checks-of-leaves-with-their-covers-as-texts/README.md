# Checks of leaves with their covers, as texts

These are texts, not a program: 32,134 Lean files of the package `NPKM` (# stands for a number), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each package with the list of its names in `names/`. They stand below `NPKJN.MKV1` (inputs 24 to 27).

## What a file says

* `NPKM (for instance NPKM.MA0x959BaseV1)`: 32,134 files. The kernel computes the test sideB on the numbers of this file and it answers yes; the test: the side conditions of all tubes of one box at once. Of 8 files drawn by lot 6 compute besides that each tube holds exactly one solution, which is excluded (test tubeBC), and 2 that its keys are right (test keyB).

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 21.7 GB plain, 2.75 GB packed.

| kind | files | KB packed a file |
|---|---|---|
| `NPKM` | 32,134 | 86 |

## Where the numbers come from

Where a file holds long integers, they were searched in floating point, rounded and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

The imported modules. Whether a kind reads a data file besides them was not looked at.

## Heads

The first comment of many files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
