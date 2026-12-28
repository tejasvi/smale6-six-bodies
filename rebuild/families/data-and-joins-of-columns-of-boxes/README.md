# Data and last files of columns of boxes

This folder writes 284 Lean files of input 1: the first and the last file of 142 **columns**. A column is a box in five real parameters, or a few such boxes that are treated together. It is cut into **chunks**, and Lean's kernel computes a test for every chunk. The files between the first and the last one, the pieces `..P<number>`, come from the folder pieces-of-columns-of-boxes; the data and last files of the other columns `VQ2GMC` and `VQ2GTC01` and of all columns `VQ2GWC` come from the folder exclusion-trees-over-bulk-columns.

| names | files | what a file holds |
|---|---|---|
| `VQ2GMC..D` (53), `VQ2GTC00..D` (44), `VQ2GTC01..D` (45) | 142 | the data of a column: its trees and the boxes of its chunks |
| `VQ2GMC..Glue` (53), `VQ2GTC00..Glue` (44), `VQ2GTC01..Glue` (45) | 142 | the theorem about the whole column |

## What the files say

**Data of a column.** The box is cut along a tree, and at each leaf of a tree stands the number of the test that succeeds there, the number of a region that is treated elsewhere, or the word that a new chunk begins. The file holds

| number | content |
|---|---|
| `tslab` | the trees of all chunks, one behind the other |
| `oslab` | where each tree begins |
| `bslab` | the boxes of the chunks |
| `aslab` | for each chunk a mask of eight bits: the labels `e` that are still open there |
| `kslab`, `koslab` | the chunks that begin inside of each chunk, and where their list begins |
| `rslab`, `NCH`, `NR` | the chunks at the roots, the number of chunks, the number of roots |

In large columns the numbers are cut into groups of 64 chunks (`tg_..`, `og_..`, `bg_..`, `ag_..`, `kg_..`, `ks_..`). The short functions behind them read the numbers; `okAt k` is the test over chunk k: the test succeeds on its tree, and the chunks that begin inside of it have the boxes and masks that the file says. `kcheck` lets the kernel compute it.

**The last file.** `..Glue` puts the tests of all pieces together (`allK`, `allR`) and follows the trees from the leaves to the roots. The last theorem is `rootsOK_<column>`: no normal form of a configuration has its parameters in the column, whatever its labels (`qc` below 3, `e` below 8), unless it lies in a region that is treated elsewhere.

## What the tables hold

* `data/index.tsv`: number of the table, number of its files, first and last module.
* `data/tables/<number>.tab.gz` (hexadecimal digits, packed with gzip): up to 50 files. For a file with data: its trees, nothing else. For a last file: where the pieces end.
* `program/column.py` computes from the trees the boxes, masks, lists and places of all chunks and writes the numbers; `program/cells.py` has the formula for the box of a column out of its number; `program/join.py` writes the last files; `program/table.py` reads the tables and says how they are built; `program/make.py` finds the table of a file.

The trees were found by a search (where to cut, which test), so they are kept. Everything else is computed, with whole numbers only, so the bytes are the same on every machine. A wrong table cannot give a wrong theorem: Lean checks everything again.

## How it is called

    bash make.sh VQ2GMC00k3N1J10986Glue OUT

writes `OUT/VQ2GMC00k3N1J10986Glue.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` (3.8 or later; `PYTHON=..` names another one) with its standard library, nothing else, and reads nothing outside this folder. A file takes some seconds.

## Same bytes

Every one of the 284 files was written once by this folder, with nothing but Python 3.13 and its standard library, and its SHA-256 compared with `data/new_sums.tsv.xz`: 284 the same, none other, none missing. With the old first comment put back in its place, all of them have the SHA-256 of the list of Lean sources.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled.

## Compiling

`lean -DElab.async=false`, Lean 4.35.0. A file needs the compiled files of its import lines and nothing else. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
