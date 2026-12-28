# Certificates of trees of boxes in further charts, input 1

A program, grade A: it writes the texts byte for byte, with a neutral head. 281,672 files, 1.10 GB of text, out of 16 MB of tables: `WH2.._<box>_m<n>` (101,507), `Y13.._<box>_m<n>` (103,822), `G56W8..`, `G46S1..`, `G56OS..` (75,306) and `EBQ0..` (1,037).

    bash make.sh WH2ZQK_10e_m000 OUT              one file
    bash make.sh WH2ZQK_10e OUT                   all files of one box; Y13KpFCen: all files of one part
    bash make.sh all OUT 64                       all files, with 64 processes
    bash make_many.sh NAMES OUT 64                the files that the file NAMES names (one name a line), with 64 processes
    bash make.sh sums OUT 64                      no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) with its standard library and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

The folder `certificates-of-trees-in-five-and-six-parameters` holds files of the same form for other charts, printed by the same program.

## What a file says

A file has a box `R`, given by ten or twelve whole numbers in units of 2^-40: intervals for five or six real parameters. `T0` is a tree of cuts of this box, and for each box that is left at its ends `TR` has a small tree of cases. Lean's kernel computes, box after box, that `treeCheck` accepts the small tree (`okRange s c = true`, or `ok j = true`): at a cut it halves one of the intervals; at a test, a computation with Taylor polynomials in whole numbers has to show that the equations have no solution on the box; an end is allowed where nothing is open any more, or where the box lies in one of a few regions that other theorems treat. The modules that join these files (texts, in another folder) draw the conclusion for the whole box.

| files | number | charts |
|---|---|---|
| `WH2ZQK`, `WH2ZRXK` | 37,610 | mu2^(-1/6), 1 + mu2 u and Q/P |
| `WH2SBK`, `WH2SGIK`, `WH2Q0..`, `WH2Q1..`, `WH2Q2..` | 63,897 | the face mu2^(-1/6) = 0, where the masses are far apart, and next to it |
| `EBQ0..` | 1,037 | an edge of this face |
| `G56W8..`, `G46S1..`, `G56OS..` | 75,306 | one or two double points at infinity |
| `Y13..` | 103,822 | a tube around a double point at infinity, six parameters |

## How the program works

* `data/trees.tsv.xz`: one line a file: name, number of its form, how many tests at most are left at an end of `T0`, how many boxes one step of the kernel takes (0 = one, or fixed in the form), the box, and the whole tree as one string of digits. The digits (base 16) in the order in which the tree is walked through: 0 to 4 and a cut an interval, first the lower half, then the upper; 5, n and n digits: a test with this mask; 9, k, l and k + 16 l digits: a test with a long mask, which says how the computation is to be done; 6 nothing open; 7, n and n digits: a region.
* `program/trees.py`: cuts the tree into `T0` and `TR` (the largest parts with at most so many tests), packs them into numbers and fills them into the form;
* `data/forms.json`: the 32 forms, the lines that are the same in many files, and how many lines the first comment has;
* `data/index.tsv`: the tables are cut into blocks of up to 4,000 files, each a stream of its own; here stands where a block begins;
* `program/write_files.py`: the command above, `program/write_names.py`: the one for a list of names; `data/sums.tsv.xz`: module and SHA-256 of its text.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The first lines of each text, a plain comment, were written anew for this release, as many lines as there were before (three or four). From the next line on the texts are the ones that were compiled. Tested for all 281,672: the text that was compiled was read, its SHA-256 held against the published list, and everything below its head compared with what the program writes; every one is the same. The compiled files do not hold the comment.

## What was compared

`bash make.sh all` of this folder wrote all files, and the SHA-256 sums of the files on the disk are the ones of `data/sums.tsv.xz`; Python 3.13.5 and 3.14.4. A changed digit in a tree is seen (end code 3). `bash make_many.sh` with the names of all files wrote the same files.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0, options `--threads=1 -DElab.async=false`.
