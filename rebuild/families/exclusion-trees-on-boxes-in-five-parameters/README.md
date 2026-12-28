# Exclusion trees on boxes in five parameters

A program with its tables. It writes 3,223,269 Lean files, all of them below the closing files of input 1; `MAP.tsv` has one line for each kind, and every name fits exactly one line.
**Neutral head**: the first comment of a text as it was compiled named programs and folders of ours; here it says in the same number of lines what the file is. In the files
`X` of trees whose checks stand in files of their own one line comment further down (`-- the .. checks of this module are in ..`) was changed in the same way. A plain comment
is not stored in the compiled file, so it changes nothing there. `data/new_sums.tsv.xz` has for every module the SHA-256 of the list of the Lean sources and the SHA-256 of the
text as this folder writes it.

## What the files say

In this part of input 1 a point of the equations (`NSDFormPoint`, with the unknowns P and Q) has three real chart coordinates s, t, psi and one complex number Y: P, 1/P, 1/(t P) or
Q/P, as the chart wants it. `KillOKPol At Fib Reg B` says: no point outside the region `Reg`, with chart coordinates given by `At` and a value Y given by `Fib`, lies in the box B. A box is a
row of ten whole numbers in units of 2^-40, two ends for each of s, t, psi, Re Y, Im Y. The closing files put the boxes of a chart together.

For given s, t, psi and Y the other unknown is one of three cube roots, and three distances come out of square roots with two signs each: up to 24 branches. The proof for a box
is a tree. A node halves the box across one of the five parameters, or it shows that no branch is possible on its box: for each branch it names a test, and the kernel
evaluates that test with enclosures by linear forms in whole numbers (some number is not 0, or is not a positive real, on the whole box). A leaf can also say that its box
lies in the region `Reg` or outside the chart. If all tests of the tree have the wanted answer, the statement holds for the whole box.

A tree has up to some ten thousand leaves, too many for one evaluation. So it is cut into portions of at most four or eight leaves, and one tree gives these files:

| file | content |
|---|---|
| `X` | the tree in six whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the branches (all of them), the portions below each portion, and where that list begins; then the functions that read them |
| `XK0`, `XK1`, .. | `kcheck ch_j : okRangeG okAt a n`, the kernel's evaluation of the portions a .. a + n - 1, dealt out in turn |
| `XJ<..>_<n>` | the checks of one such file once more in smaller files, where the machine had too little memory |
| `XGlue` | from the checks to the statement for the box of the first portion |
| `XPil` | the same with the ten numbers of the box written out |

## The program

Everything follows from the tree. `program/cut_trees.py` cuts it into portions (from the leaves up, always the heavier half first), numbers them, halves the boxes on the way
down and writes the six numbers. `program/module_texts.py` puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in.
There are no floating point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each branch. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `data/trees-NNN.xz` | 284,420 trees in 157 tables. A table is one text: the number of trees, then a line for each (name; style; number of files with checks; 1 for `XGlue` and 2 for `XPil`; open labels; box; number of digits), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/index.tsv` | first and last tree of every table |
| `data/styles.tsv`, `data/forms/` | 64 styles: which running texts, how many leaves a portion has at most, how many portions a check has |
| `data/dealt-again.tsv.xz` | the files with checks that were dealt out once more, and into how many |
| `data/other-editions.tsv` | 4,969 trees whose checks or `XGlue` were made beside another edition of `X`: another number of portions a check, another list of opened namespaces, or one more option line |
| `data/new_sums.tsv.xz` | module, SHA-256 of the list of the Lean sources, SHA-256 of the text as this folder writes it |
| `names/` | the names of four lines of the map |
| `program/make_data.py` | how the tables were made out of the finished texts |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Every one of the 3,223,269 texts was written by this folder in a bare Debian 13 (python 3.13.5, nothing else) and has the SHA-256 that `data/new_sums.tsv.xz` gives. With the first
comments as they were compiled in the place of the neutral ones the same program wrote all texts once more, and every one had the SHA-256 of the list of the Lean sources.

## Size and time

29.3 GB of texts become 592 MB: 364 MB of tables and 228 MB for the sums. One text takes less than a second, two or three where the tree is large; all of them took nine minutes on 60
processors.

## Compiling the texts

Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads no data file and starts no program; the option `Elab.async false` stands in the texts. The files with checks have no
library but the small one of the tests; one check takes seconds to minutes and up to some gigabytes of memory.

**Files with a stored warning.** The 283,509 files `XGlue` make Lean warn about a variable that is not used, and Lean stores the warning together with the place of the text on the disk. Compiled in another folder
such a file has the same definitions, statements and proofs, but not the published SHA-256; the map says `warning stored` for them. Which files these are was read from our compiled files, one for each of
160 running texts of `X`, `XGlue` and `XPil` and 180 more by lot, checks among them: every `XGlue` has the warning, no other file.
