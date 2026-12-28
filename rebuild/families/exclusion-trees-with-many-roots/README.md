# Exclusion trees with many roots

A program with its tables. It writes 2,489,831 Lean files, all of them below the closing files of input 1; `MAP.tsv` has one line for each kind, with the lists of the names in `names/`.
**Neutral head**: the first comment of a text as it was compiled named programs and folders of ours; here it says in the same number of lines what the file is. A plain comment
is not stored in the compiled file, so it changes nothing there. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this folder writes it.

## What the files say

The same method as in the folder exclusion-trees-on-boxes-in-five-parameters, for other charts. A point of the equations (`NSDFormPoint`) has three real chart coordinates and one
complex number in each chart, so a box is a row of ten whole numbers, two ends for each of five parameters. The statement about a box B, `KillOK.. .. Reg B`, says: no point outside the
region `Reg` has its chart coordinates in B. (The letters behind `KillOK` name the chart: `KillOKGZ` and `KillOKZQ` for the zooms at small q, `KillOKSQh1` for the charts with a square
root, `KillOKW0b`, `KillOKU0Z`, `KillOKXW`.) The closing files put the boxes of a chart together.

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it shows that some of the at most eight labels (branches of the roots that occur) are
not possible on its box: for each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A leaf can also say that its box lies in `Reg` or
outside of the chart. If all tests of the tree have the wanted answer, the statement holds for the whole box.

A tree is cut into portions of a few leaves, and here one file can hold the trees of many boxes:

| file | content |
|---|---|
| `X` | one tree or many in six (for many: eight) long whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, and where that list begins; for many trees also the first portion of each and its box. Then the functions that read them, and the kernel's evaluations: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1, `kcheck rr_j` for the first boxes |
| `XGlue` | from these evaluations to the statement for the box of every tree. In some charts `X` holds this part too |
| `SQR..Gg.._<n>`, `SQR..Gs.._<n>` | the same part for some forty `X`, one after the other |
| `G..R` | a small tree above the boxes of some `X` and of other `G..R`: from the statements about its parts to the statement about the whole box |

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/forest_texts.py` packs the numbers and puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in. There are no floating
point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `data/trees-NNN.xz` | 1,535,188 trees of 975,834 files `X` in 243 tables. A table is one text: the number of files, then a line for each (name; style; 1 with `XGlue`; 0; box of each tree, with its open labels where these are not all eight; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/groups-NNN.xz` | the 534,801 files `G..R`: name; form; words that stand behind a part in the proof; box; small tree; parts (name, number of the tree in it, which of the words) |
| `data/batches-NNN.xz` | the 11,683 files with the statements of many `X`: name; form; the `X`, each with the number of its checks and the portions a check |
| `data/index.tsv` | first and last name of every table |
| `data/styles.tsv`, `data/forms/` | 99 styles: which running texts, how many leaves a portion and a check have at most, how many portions or first boxes a check has |
| `data/new_sums.tsv.xz` | module, SHA-256 of the text as this folder writes it |
| `names/` | the names for the lines of the map |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Every one of the 2,489,831 texts was written by this folder in a bare Debian 13 (python 3.13.5, nothing else) and has the SHA-256 that `data/new_sums.tsv.xz` gives. With the first
comments as they were compiled in the place of the neutral ones the same program wrote all texts once more, and every one had the SHA-256 of the list of the Lean sources. From the first `import` on
both texts are the same letter by letter, and in all 2,489,831 the first `import` stands on the same line in both: Lean writes line numbers into a compiled file.

## Size and time

60.4 GB of texts become 506 MB. One text takes less than a second, two or three where the trees are large; all of them took six minutes on 20 processors, with at most
one GB of memory for each.

## Compiling the texts

Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads no data file and starts no program; the option `Elab.async false` stands in the texts of `X`. These files have no library but the
small one of the tests; one check takes seconds to minutes and up to some gigabytes of memory.

**Files with a stored warning.** The files that hold a statement for the boxes of trees (`XGlue`, `SQR..Gg.._<n>`, `SQR..Gs.._<n>`, and 8,321 files `CmhB1..` that have checks and statement in one; 987,517 in all) make Lean
warn about a variable that is not used, and Lean stores the warning together with the place of the text on the disk. Compiled in another folder such a file has the same definitions, statements and proofs, but not
the published SHA-256; the map says `warning stored` for them. Which files these are was read from our compiled files, one for each of the 335 running texts (173 with the warning, 162 without). 56 files of this
folder were compiled again from the texts that it writes: 27 with the warning gave our content under another SHA-256, 27 without it the published SHA-256, and two had not ended when this was written.
