# Pieces of columns of boxes

This folder writes 739,564 Lean files of input 1, all with names `VQ2G..C..k..J..P<number>`. A **column** is a box in five real parameters; it is cut into **chunks**, and a test is computed for every chunk. The chunks of a long column are divided among several files, its **pieces**. The theorem that turns the answers of the tests into a statement about the whole column stands in the file `..Glue` of the same column.

| names | files | what a file holds |
|---|---|---|
| `VQ2GNC..P..` | 282,708 | a box, its trees, and the tests over its chunks |
| `VQ2GRC11..P..` | 58,341 | the same with another form of the test |
| `VQ2GTC11..P..` | 45,971 | the same with a third form of the test |
| `VQ2GMC..P..` | 329,141 | the tests over the chunks of a column whose trees stand in its file `..D` |
| `VQ2GWC..P..` | 20,055 | the same |
| `VQ2GTC00..P..`, `VQ2GTC01..P..` | 3,348 | the same |

## What the files say

**Pieces with their own trees** (`VQ2GNC`, `VQ2GRC`, `VQ2GTC11`):

| part | content |
|---|---|
| `R` | the box of the piece: lower and upper end on each of the five axes, whole numbers |
| `T0` | the top tree. It cuts `R` in the middle along one axis, then the halves, and so on; its leaves are the chunks |
| `TR` | one small tree for every chunk: further cuts, and for each part the number (hint) with which the test succeeds, or the number of a region that is treated elsewhere |
| `BN` | the boxes of all chunks, one behind the other in one large number |
| `bx` | Lean's kernel computes: the boxes that `T0` makes out of `R` are those in `BN` |
| `ch0`, `ch1`, .. | the kernel computes the test `okAt` over every chunk; it answers yes |

**Pieces that are lists of tests** (`VQ2GMC`, `VQ2GWC`, `VQ2GTC00`, `VQ2GTC01`): the trees of the whole column stand in its file `..D`. The piece has one test `ch_<n>` for every range of chunks and the theorem `pk_<number>`: for every chunk from the first to the last of this piece the test answers yes. The first piece of a column also tests the ranges of its roots (`rr_..`).

## What the tables hold

The trees were found by a search (where to cut, which hint), so they are kept in tables. Everything else follows from them.

* `data/index.tsv`: number of the table, number of its files, first and last module.
* `data/tables/<number>.tab.gz` (hexadecimal digits, packed with gzip): up to 3,200 files. For a piece with trees: its box, its top tree, and for each chunk the number of its small tree in a dictionary of the table. For a list: how many chunks its ranges have; most have one, and most pieces begin where the one before them ends, so such a file needs about ten bytes.
* `program/table.py` reads the tables and says how they are built, `program/text.py` writes the texts, `program/make.py` finds the table of a file.

The boxes `BN`, the number of the tests with a hint in the first comment, and all lines `ch..` are computed from the trees. Only whole numbers are used, so the bytes are the same on every machine. A wrong table cannot give a wrong theorem: Lean checks everything again.

## How it is called

    bash make.sh VQ2GNC01k1N1J11902P238 OUT

writes `OUT/VQ2GNC01k1N1J11902P238.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` (3.8 or later; `PYTHON=..` names another one) with its standard library, nothing else, and reads nothing outside this folder. A file takes a second or two.

## Same bytes

Every one of the 739,564 files was written once by this folder, with nothing but Python 3.13 and its standard library, and its SHA-256 compared with `data/new_sums.tsv.xz`: 739,564 the same, none other, none missing. With the old first comment put back in its place, all of them have the SHA-256 of the list of Lean sources.

**Neutral head.** The first lines of a text as it was compiled are a plain comment `/- .. -/` that names the program that wrote it and a folder of ours. In this folder the comment is neutral, with the same number of lines; nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the text as this program writes it and the SHA-256 of the text as it was compiled.

## Compiling

`lean -DElab.async=false`, Lean 4.35.0. A file needs the compiled files of its import lines and nothing else. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
