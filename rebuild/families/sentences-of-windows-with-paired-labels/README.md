# Sentences of windows with paired labels

291,736 Lean files of the packages `SCEB1` and `DL2bLean1`, a part of input 3: the files that hold sentences and no numbers. The program prints every one of them again byte for byte: 22.1 GB of text out of 8.1 MB of tables. It computes nothing.

## What the files say

The region is cut into windows: a box of two parameters and a strip of a third one. In a window a certified root of the equations is known, and the further conditions have to fail for a set of labels (a label is a choice of signs and branches). Two stages of interval calculation in whole numbers show it. The numbers of a window stand in its files `S<n>` (the first stage) and `..Data` (the second stage). These files are not here: they go out as texts, in the packs of `windows-two-strips-paired-labels` and `windows-tight-boxes-and-records-as-texts`. Here are the files that call the tests on these numbers:

| file | files | what it holds |
|---|---|---|
| `..C<n>` | 176,752 | the tests: for every small box a theorem on the steps that all labels share and one for each label, all computed by the kernel |
| `..Hok<n>` | 52,906 | these theorems put together into one hypothesis |
| `WM`, `KQ<n>`, `KZ<n>`, `K<n>Q<n>` | 53,716 | theorem `kill`: the window, or a part of its labels |
| `SCEB1.J..` | 8,356 | windows put together to lines |
| `SCEB1.S2CoverV1` and five more | 6 | general theorems for these windows and their covers |

`RestBoxKillAll B`, the statement of `kill`, says: no end of a curve of solutions with positive masses and with the further properties that `GBR9.Red9At` lists has its leading coefficients in the set `B` (`Red9At` is an implication that ends in `False`); three kinds of ends are set aside by the hypotheses of that definition (`RG.SpecV2`) and treated elsewhere. In these files `B` holds only points over the certified root of the window, with a real positive ratio r_K = m4/m0, in the sign class `MonoGP3n` and with one of the labels that the file names.

The same files of the packages `CLEBW1` to `CLEBW5` are written by the folder `sentences-of-the-leaf-pieces`.

## What the program does

`bash make.sh MODULE OUT` writes the text of MODULE to `OUT/<path>.lean`. It reads nothing outside of this folder.

    python3 -I -B program/write.py --all OUT LANES     all files
    python3 -I -B program/write.py --sums LANES        only the SHA-256 of every text
    python3 -I -B program/write.py --list              the names

A file `..C<n>` holds a stretch of one long list of theorems: for every box (i, j) of the window the shared one and one for each label, then for every box k below it two kinds more. `data/books` keeps for each window how many boxes there are, the labels, and how many theorems each file holds; `data/forms.json` keeps the wording, 15 forms with marks for the numbers. `program/sentences.py` puts them together, and in the same way the file `..Hok<n>`. The other files are short and stand in the tables as whole texts.

## What was compared

All 291,736 texts were written by this folder on a plain Debian 13 (Python 3.13.5) and compared by SHA-256: 238,170 are the same as the published ones byte for byte. In 53,566 files (`WM` and `SCEB1.J..`) the head comment was made neutral before; the program writes them with the new head, and `data/new_sums.tsv.xz` holds both sums (module, published sum, sum as written).

## What is not here

The files `S<n>` and `..Data` of these windows, and the general theorems of the two packages that stand in the common library.

## Versions and time

Python 3 with its standard library (tried with 3.13 and 3.14) and the program zstd, nothing else. All files together take two minutes of one processor.

Lean 4.35.0, Mathlib at commit 56a005855ea1. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`. The files read nothing but their imports and start no program.

## Stored heads

The head comments (`/-! .. -/`) name the program that wrote the file and the short name of its maker. They are part of the compiled file.
