# Exclusion trees on strip charts

A program with its tables. It writes 298,914 Lean files `HLQP_..`, the checks and statements of 118 strips; they stand below the closing files NSTopFinalQi14_v1, NSTopFinalQi864_v1 and
NSTopFinalQh864_v1 of input 1. `MAP.tsv` has one line for each kind, and every name fits exactly one line.
**Neutral head**: the first comment of a text as it was compiled named programs and a folder of ours; here it says in the same number of lines what the file is. A plain
comment is not stored in the compiled file, so that file is the same. `data/new_sums.tsv.xz` has for every module the SHA-256 of the list of the Lean sources and the SHA-256
of the text as this folder writes it.

## What the files say

In this part of input 1 a point of the equations (`NSDFormPoint`) has the numbers mu2, u, P and Q. Near the places where 1/Q or Q/P is 1 there is a chart with a complex number
tau: 1/Q = 1 - tau^2 (strips `HLQP_qi..`) or Q/P = 1 - tau^2 (strips `HLQP_qh..`), with |tau| at most T0 and Re tau not negative. The names give the range of mu2 (`1_2`: from 1 to 2),
the side of u (`u0`: |u| at most 1, `u1`: at least 1, then 1/u stands in its place) and the quarter of the plane of u (`q0` .. `q3`).

`KillOK<chart> Reg mlo mhi T0 B` says: no point outside the region `Reg`, with mu2 between `mlo` and `mhi`, has its five real coordinates mu2, Re u, Im u, Re tau, Im tau in the box B. A box is
a row of ten whole numbers in units of 2^-40, two ends for each coordinate. The proof for the box of a strip is a tree: a node halves the box across one coordinate, or a test
with enclosures by linear forms in whole numbers shows that no point is there, whatever the signs of the square roots are; a leaf can also say that its box lies in the region.

A tree has up to three million such tests. It is cut into portions of at most four leaves, and these files belong to one strip `X`:

| file | content |
|---|---|
| `XD` | the tree in four long whole numbers: digits of the portions, their boxes, a record for each portion, the portions below it |
| `XDp0`, `XDp1`, .. | the same numbers in literals of at most 8192 hexadecimal digits, where one module would be too large |
| `XC0`, `XC1`, .. | `kcheck ch_d : okRange .. a n`, the kernel's evaluation of the portions a .. a + n - 1, up to 25 in a file |
| `XG` | the checks put together, and `root_X`: the statement for the whole box |

## The program

Everything follows from the tree. `program/cut_trees.py` cuts it into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/strips.py` writes the four numbers, shares the portions out to the checks (one check costs at most 16, a test counts 1 and a leaf in the region .05) and puts the
texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in. The only floating point numbers are these costs, sums of 1 and .05 in a
fixed order, so every machine writes the same text. The strips were made one after the other, and the way in which the numbers are written changed a few times: the first line of
each table says which way it is.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `data/HLQP_...xz` | one table for each strip: a line of settings, a line with the digits of the tree, explained at the head of `program/cut_trees.py` |
| `data/forms/` | the running texts |
| `data/new_sums.tsv.xz` | module, SHA-256 of the list of the Lean sources, SHA-256 of the text as this folder writes it |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Every one of the 298,914 texts was written by this folder in a bare Debian 13 (python 3.13.5, nothing else) and has the SHA-256 that `data/new_sums.tsv.xz` gives. With the first comments
as they were compiled in the place of the neutral ones the same program wrote all texts once more, and every one had the SHA-256 of the list of the Lean sources.

## Size and time

8.9 GB of texts become 55 MB: 34 MB of tables and 21 MB for the sums. One text takes less than a second for a small strip and up to a minute and a half for the largest, because the
whole tree is cut each time; there it needs up to 4 GB of memory, so eight such calls side by side need 32 GB. All of them (`all`) took two minutes on 24 processors.

## Compiling the texts

Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads no data file and starts no program; the option `Elab.async false` stands in the texts. The files with checks and
numbers need no Mathlib, only the small library of the tests; a file with checks needs up to some 30 GB of memory, `XG` of a large strip as well.
