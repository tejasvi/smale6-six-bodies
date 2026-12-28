# Second-stage certificates near a pole, and six single files: as texts

15,880 Lean files that no program of this release writes and that stand in no other folder. They go out as they are. `texts.list` names them all, `MAP.tsv` gives one line for every kind, and the names of each line stand in `names/`.

## The packages

| package | files | what they are |
|---|---|---|
| `MixTMS` | 15,874 | second stage of a census near a pole: one box that the first census had left to be cut again, with small certificates of its own (whole numbers and the tests on them), put together into the statement for that box |
| `P55L` | 4 | four files of lemmas under the tubes of the package P55L (written by hand) |
| `RBCLEB` | 1 | one tube of the roots over a box of a grid (theorem tight_..) |
| `MixTMKitsW224` | 1 | constants of the equations, rounded to 224 bits, for the tests in the certificates |

A file `MixTMS..` imports the census file of its parent box, `MixTMCensus..` (folder `census-certificates`); its first comment names the parent and the line of the census that it closes.

## Where the numbers come from

Programs printed these files from the results of searches in floating point. Nothing about a search enters the proof: a file holds its numbers, as whole numbers or fractions, and Lean's kernel evaluates the tests on them. Other numbers that pass the same tests would do as well.

## Size

0.04 GB in 1 pack: sorted by name, `zstd -16 --long=27`, about 2.3 KB a file. Every text was held against the published list of SHA-256 sums before it was packed, and every finished pack was read once more.

## Heads

The first comment of a file names the program that printed it and its maker by short names. It is part of the compiled file and stays as it is.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file and start nothing while they compile.
