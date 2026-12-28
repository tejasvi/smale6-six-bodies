# Columns of boxes in one file

This folder writes 71,505 Lean files of input 1, 20 GB of text, out of 460 MB of tables. Their names begin with `VQ2B` and `VQ2FMC`. A **column** is a row of boxes in five real parameters, its roots. Trees cut every root into smaller boxes, and a test is computed over the pieces. The sisters of these files whose tests are spread over several files (`VQ2G..P..`) are written by the folder `pieces-of-columns-of-boxes`.

| names | files | what a file holds |
|---|---|---|
| `VQ2B..J<number>`, `VQ2FMC..J<number>` | 35,158 | a whole column: its boxes, its trees, and the tests |
| the same with `Glue` | 35,224 | from the answers of the tests to the statement `rootsOK_<column>` |
| `VQ2FMC..D` | 66 | the boxes and trees of a long column, without the tests |
| `VQ2FMC..P<number>` | 1,057 | the tests over one part of such a long column |

## What the files say

`rootsOK_<column>` says `RootOK` for every root of the column and each of its labels: no solution off the slice, in the variables of the D form, has its coordinates in this box with this label, apart from the regions that other files treat. The theorems `NSTopBulkS11_C00`, `NSTopBulkS11_C01`, `NSTopBulkS11_C10` and `NSTopBulkS11_C11` of input 1 use it.

The trees of a column are cut into **chunks**, so that the kernel can test one after the other. The file of a column holds seven large whole numbers:

| name | content |
|---|---|
| `tslab` | the trees of all chunks, one hexadecimal digit a step: cut the box in the middle along an axis, a test with its number (hint), done, a region that is treated elsewhere, or: a further chunk begins here |
| `bslab` | the boxes of all chunks, ten numbers each |
| `oslab` | where each chunk begins in `tslab` |
| `aslab` | which labels are still open in a chunk (all of them, in every file here) |
| `kslab`, `koslab` | which further chunks begin in a chunk, and where its list begins |
| `rslab` | the chunks with which the roots begin |

In the longer files such a number is written in parts of 65,536 digits. Then the kernel computes the test `okRangeG` over every range of chunks (`ch_0`, `ch_1`, ..) and over the roots (`rr_0`, ..); it answers yes.

## What the program does

The trees were found by a search (where to cut, which hint), so they are kept in tables; the search is not in this folder. `program/columns.py` makes the seven numbers out of the boxes of the roots and the trees: the box of every chunk by halving, the order of the chunks, and all places. Everything else in a text is a list of forms, pieces of text with whole numbers in them.

* `data/trees/`, `data/trees.tsv`: for each column the boxes of its roots and its trees. A list at the beginning of each pack holds the pieces that come back (what stands between a cut and the end of a leaf: tests with their numbers, then done, region or further chunk); a tree is a row of digits, each a cut or the number of a piece. `trees.tsv` names the pack in which a column stands.
* `data/forms.xz`, `data/files/`, `data/files.tsv`: the forms, and for each file which forms follow each other and their numbers, as differences to the last use of the same form.
* `program/write_texts.py` puts the texts together and explains the marks in the tables.

Nothing in the tables has to be believed: a wrong tree or box could only make a test fail. Only whole numbers are used, so the bytes are the same on every machine.

## How it is called

    bash make.sh VQ2B5C00k2J0000 OUT           one file, OUT/VQ2B5C00k2J0000.lean
    bash make_many.sh NAMES OUT                all files named in NAMES; LANES=<n> processes side by side, else one a processor

It needs Python 3.8 or later with its standard library, nothing else, and reads nothing outside this folder (`INPUTS.tsv`: none). A file takes a quarter of a second, the longest ones about a second; all took two minutes with 64 processes.

## Same bytes

Every one of the 71,505 files was written once by this folder and its SHA-256 compared with `data/new_sums.tsv.xz`: all the same, none missing.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and folders of ours. Here this comment is neutral, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled; each of the compiled texts was held against the list of the Lean sources before its comment was changed.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. A file needs the compiled files of its import lines and nothing else.
