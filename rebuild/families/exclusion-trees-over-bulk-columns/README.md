# Exclusion trees over bulk columns

A program with its tables. It writes 428,550 Lean files, the columns `VQ2GMC..`, `VQ2GWC..` and `VQ2GTC..`, all of them below the files NSTopBulkS11_C00, _C01, _C10 and _C11 of input 1, one for
each chart. `MAP.tsv` names 81,166 of them, the files `..D` and `..Glue`, with the lists of the names in `names/`: the files `..P<n>` (347,384) are written by the folder pieces-of-columns-of-boxes too
and stand in its map. The columns `VQ2B..` and `VQ2FMC..` are in the folder columns-of-boxes-in-one-file.
**Neutral head**: the first comment of a text as it was compiled named programs and folders of ours; here it says in the same number of lines what the file is. A plain comment
is not stored in the compiled file, so it changes nothing there. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this folder writes it.

## What the files say

The same method and the same program as in the folder exclusion-trees-with-many-roots, for the bulk of the charts of input 1: the masses far apart, away from the special curves. There the boxes in
five parameters are not listed one by one; box number i of a chart and a band is computed (`bulkRootBox`, `rootBoxM`), and a file covers a column of them. `RootOK .. qc B` says: no point of the
equations outside the regions that other theorems treat has its chart coordinates in the box B.

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it shows that some of the at most eight labels (branches of the roots that occur) are not possible
on its box: for each of them it names a test and says how it is to be computed, and the kernel evaluates that test with enclosures in whole numbers. A leaf can also say that its box lies in one of
the regions or outside of the chart. If all tests of the tree have the wanted answer, the statement holds for the whole box.

| file | content |
|---|---|
| `XD` | the trees of a column in long whole numbers (digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, where that list begins, the first portion of each tree) and the functions that read them. In some columns the numbers stand in groups of 64 portions |
| `XP000`, `XP001`, .. | a part of the kernel's evaluations each: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1, `kcheck rr_j` for the first boxes, and the theorem `pk_<p>` that takes them together |
| `XGlue` | from the evaluations to the statement for the boxes of the column |

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/forest_texts.py` packs the numbers and puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in. There are no floating
point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `data/trees-NNN.xz` | the trees of 40,583 columns, 223,572 trees, in 223 tables. A table is one text: the number of columns, then a line for each (name; style; 1 with `XGlue`; number of files `XP..`; box of each tree, with its open labels where these are not all eight; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/index.tsv` | first and last name of every table |
| `data/styles.tsv`, `data/forms/` | 286 styles: which running texts, how many leaves a portion and a check have at most, how many first boxes a check has |
| `data/new_sums.tsv.xz` | module, SHA-256 of the text as this folder writes it |
| `names/` | the names for the lines of the map |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Every one of the 428,550 texts was written by this folder in a bare Debian 13 (python 3.13.5, nothing else) and has the SHA-256 that `data/new_sums.tsv.xz` gives. With the first
comments as they were compiled in the place of the neutral ones the same program wrote all texts once more, and every one had the SHA-256 of the list of the Lean sources. The files
of 142 further columns, divided in another way, are not written here.

## Size and time

19.7 GB of texts become 398 MB. One text takes a few seconds where the trees are large (its whole table is unpacked for it); all of them took four minutes on 40 processors, with at most
one GB of memory for each.

## Compiling the texts

Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads no data file and starts no program; the option `Elab.async false` stands in the texts. The files with evaluations have no library but
the small one of the tests; one evaluation takes seconds to minutes and up to some gigabytes of memory.

**Files with a stored warning.** The 40,583 files `XGlue` and 131 of the files `XD` (`names/trees-alone-with-a-warning-01.xz`) make Lean warn about a variable that is not used, and Lean stores the warning together
with the place of the text on the disk. Compiled in another folder such a file has the same definitions, statements and proofs, but not the published SHA-256; the map says `warning stored` for them. Which files
these are was read from our compiled files, one for each of the 304 running texts that the map's files have (132 with the warning, 172 without). Five files of the map were compiled again from the texts that this
folder writes: two `XGlue` gave our content under another SHA-256, three `XD` without a warning the published SHA-256.
