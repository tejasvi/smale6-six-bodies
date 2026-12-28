# Cells, trees of boxes and their exclusions, input 33

This folder writes 412,988 Lean files, all modules whose names begin with `FGR`, without the package `FGRA833`, which has a folder of its own. They are used in input 33, below the theorem `D3ASM1.LastThmR23`.

## What the files say

Near the edge of the space of masses some solutions of the equations run towards a collision or towards infinity. There the equations are written in charts in which these solutions stay finite. In such a chart a small box of the three parameters, together with one certified solution over the whole box, is called a cell. The certified cells themselves are the package `PK2`; the files of this folder turn them into statements about masses:

| files | number | content |
|---|---|---|
| `FGRPN1.ECB.C<chart>.<cell>G`, `FGRVCHART1.<chart>.CL.<cell>G` | 99,632 | the cell as a record `T` with its test, one solution for each parameter, and five discs that hold expressions of the solution, so that the branch of a root is fixed (`good`) |
| the same names without `G` | 99,632 | the equations of the cell are the chart rows of the problem (`zrow`); the cell is a chart cell of the general theorem (`cellOK`, `chartCell`, `escBranch`) |
| `<..>.CZ.<cell>` | 99,632 | the cell as a leaf of a tree of boxes: centre and half widths of its box, and what a tree asks of a leaf |
| `<..>.KC`, `KS2`, `KE`, `KT`, `KH`, `..KH`, `..K71`, `..K72` and others | 66,934 | the exclusion of one cell: discs of six to twelve expressions over the cell and one test in rational numbers; every solution in the cell meets one of the exclusion criteria of the library, `T1PL` or `TriHK` (`kill`) |
| `<..>.T.<name>` | 21,818 | several cells as one piece over the box of masses that they cover, with one exact test at one point for every cut (`piece`) |
| `<..>.K.<name>` | 10,886 | the exclusions of the cells of one tree, put together |
| `<..>.GL.<name>` and others | 4,923 | neighbouring trees carry the same solution, one exact test at one point for every pair that touches |
| the rest | 9,531 | unions of trees and the masses that they cover, certificates of boxes far out, pairs of solutions that meet, kits and last joins; see `MAP.tsv` |

`<chart>` is one of S2R, S2T, Z2F (CZ2F), B2T (CB2T), B3 (CB3), R1M (CR1M), S1Z (CS1Z), T2C (CT2C), T2R (CT2R).

## How to call it

```
bash make.sh FGRVCHART1.B2T.CZ.z6q00_0_1 OUT     # one file
bash make.sh all OUT                             # all files
```

It needs Python 3.8 or later without further packages. Nothing is read outside this folder (`INPUTS.tsv`: none).

## What the program does

The texts of one kind differ only in names and numbers. `data/` holds for every kind the templates and, for every file, its row in a table: the words with digits that differ from file to file. A word that follows from the module name, or that stands twice, is not repeated in the table. `program/fill.py` puts the row into the template; its head explains the format. There are 13,244 templates and 186 MB of tables for 3.9 GB of text.

## Where the numbers come from

They were searched, not derived. The cells come from the package `PK2`. For each cell a first program computed discs of the expressions named above with the same exact arithmetic that Lean uses, chose the point or the branch, and wrote the text only when every rational test held. The trees were found by trying cuts until every cut had a point that lies in both neighbours. Nothing about these searches enters the proof: Lean checks every test again, and a wrong number would be refused. The searches are not needed to write the texts and are not part of this folder.

## Same bytes

All 412,988 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: 412,545 are the same. One digit of a table changed gives another sum.

The other 443 files differ from the texts of that list in their comments only: there the path of a data file is cut down to the name of the file, and the name of a note, its hour or the number of a plan or of a notice is left out. The number of lines is the same, and nothing outside a comment is changed. Their compiled files therefore differ from the listed ones in these comments, not in any definition, statement or proof. `names/heads_changed.tsv` names them, each with the SHA-256 of the text as this folder writes it; all of them stand in the last line of `MAP.tsv`.

The heads of the files name the programs that wrote them first and their makers (`py/ecb_z2fcell_emit_v2.py`, `py/chart_tree_emit_v2.py`, `fkcover_v18.py` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
