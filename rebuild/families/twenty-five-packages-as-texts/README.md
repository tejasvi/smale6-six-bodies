# Twenty-five packages: as texts

292,745 Lean files of twenty-five packages. They go out as they are, not as programs. `texts.list` names them all; `MAP.tsv` says for every kind of name how many files it has, what they state and what uses them. Where a pattern can not separate a kind, the names stand in `names/`. The other files of these packages, definitions and lemmas, stand in the common library.

## The packages

| packages | used in | what they are |
|---|---|---|
| `C7E` | input 3 | tubes of solutions and their entries in the list of all solutions |
| `G1HC`, `G7HC` | input 1 | boxes that are closed by polynomial tests on small boxes |
| `C31L139`, `LBFK1H1`, `LBFK1H6`, `K35H7M3`, `K35H7M8`, `C147L`, `C147TB`, `R00J`, `H54B`, `E6K012`, `E6K123` | input 33 | small boxes in corner and edge charts, the pairs of neighbours, the unions, closed cells along two surfaces, and the equations of some three thousand charts (`C147TB`, `C147L`) |
| `HPAME1N`, `HPAME3N`, `P2G03W`, `P2G06X`, `P2G16T`, `P2G18X`, `P2G3X`, `C1819T`, `C19E` | input 35 | trees of tiles over boxes of two parameters, and the edges between neighbouring cells |
| `B80`, `C116L` | theorems `NR44Canon.CloseRERE` and `N6Final.JoinV18S` | covers of boxes by kernel tests, hundreds of small boxes a file |

## Where the numbers come from

Programs printed these files from the results of searches in floating point. Nothing about a search enters the proof: a file holds its numbers, as whole numbers or fractions, and Lean's kernel evaluates the tests on them. Other numbers that pass the same tests would do as well. The files are small when they are packed, so they go out themselves.

## Where the texts come from

The texts were taken out of our saved copies. For `C147L` and `C147TB` (10,467 files) most of them were read back out of the compiled files instead: the equations, the register maps and the first comment stand there, and what is around them follows from the name of the file. In both cases every text was held against the published list of SHA-256 sums, and all have the sum of the list.

## Size

13.5 GB plain, 2.63 GB in 2 packs: sorted by name, `zstd -19 --long=27`, about 9.0 KB a file. Every text was held against the published list of SHA-256 sums before it was packed, and every finished pack was read once more.

## Heads

The first comment of a file names the program that printed it and its maker by short names. In 14,133 of the 292,745 files such a comment held a path or another word that says nothing to a reader; the word was taken out, the number of lines is the same and nothing else was changed. `MAP.tsv` says "stored head changed" there, `data/new_sums.tsv.zst` gives for each of these texts the published SHA-256 and that of the text as it goes out. Lean keeps this comment inside the compiled file, so their compiled files have our content but not the published sum. In 73,677 other files a plain comment was changed in the same way; Lean does not keep it, so their compiled files are the published ones.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file and start nothing while they compile.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 292,745 files 275,089 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
