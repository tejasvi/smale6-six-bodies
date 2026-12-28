# Pieces of cells: contacts, exclusions, covers and joins, input 33

This folder writes 86,168 Lean files, the modules whose names begin with `T9PH2` without the cells themselves. They are used in input 33, below the theorem `D3ASM1.LastThmR23`.

## What the files say

Near the edge of the space of masses (here `512 m2 <= m3`) the equations are written in charts in which the solutions can be followed up to the edge. A cell is a small box of the three parameters of a chart together with one certified solution over the whole box. The cells (the other modules `T9PH2`, about 125,000 files) are written by the certificate program, which has a folder of its own. The files of this folder put cells together to pieces and draw the conclusions:

| kind | files | content |
|---|---|---|
| cell | 22 | a certified cell: over a box of three parameters exactly one solution of the chart equations in a box around a centre |
| table | 2,823 | the cells of one piece as a table `C`, numbered in the order of the tree of boxes, with the list of pairs of cells that touch |
| touch | 57,222 | touching cells of a piece carry the same solution: a list of pairs, for every pair one point of both boxes and the test in rational numbers that each solution lies in the box of the other; one evaluation for a whole list |
| kill | 20,871 | over the masses with 512 m2 <= m3 every solution in these cells meets an exclusion criterion of the library (predicate BandK: T1P; BandH: TriHoldQ), or every core (NkCore and Rank3) whose chart point lies in them does (BandKA: KillAt3); mostly one evaluation for a hundred cells |
| cover | 336 | the masses of the region whose parameters lie in the root box of a piece are covered by its cells: a tree of cuts whose leaves are cells or boxes outside of the region, each with an exact test |
| join | 214 | several pieces that touch as one piece: they agree over all their common masses, one exact test for every pair that touches |
| piece | 4,227 | all cells of one piece together: finitely many solutions over every mass of its closed set of masses (predicate PieceF), and what follows for the whole piece |
| frame | 453 | charts, frames and general theorems of the pieces of one chart: its equations, the masses as functions of the parameters, what a cell, a contact, a kill and a cover have to prove; written once for each chart |

`Z10` is a system of ten polynomial equations in ten complex unknowns at given mass ratios, `PieceF T M` says: over every mass of the closed set `M` the set `T` holds finitely many solutions, and they stay bounded near every mass of `M`; `T` itself is closed, lies over `M`, and every solution in it is an inner point of `T` over `M`. `BandK T` says that every solution in `T` over the masses with `512 m2 <= m3` has the property `T1P`, `BandH T` that it has the property `TriHoldQ`, `BandKA T` that every core of that region (`NkData` with the hypotheses `NkCore` and `Rank3`) whose chart point lies in `T` meets one of the criteria `KillAt3`. What these criteria exclude is defined and proved in the library.

## How to call it

```
bash make.sh T9PH2.CB.CR0KV.O0636flR0Kxk00K5 OUT     # one file
bash make.sh all OUT                                  # all files
bash make_many.sh NAMES OUT 8                       # the files that the file NAMES names, one name a line; 8 processes
```

It needs Python 3 without further packages (used with 3.13 and 3.14). Nothing is read outside this folder.

## What the program does

The texts of one kind differ only in names and numbers. `data/` holds the templates and, for every file, its row in a table: a word, a number, or a whole list of numbers (the points, the pairs, the tree). A word that follows from the module name, or that stands twice, is not repeated in the table. `program/write_texts.py` puts the row into the template; its head explains the format. There are 30,077 templates, 26,889 of them for a single file (its proof has a line for every node of its own tree, so nothing repeats), and 237 MB of tables for 5.0 GB of text.

## Where the numbers come from

They were searched, not derived. For two cells that touch a program looked for a point in both boxes at which the solution of one cell lies in the box of the other, in exact arithmetic, or it drew the contact from the contacts of both cells with a third one that they meet (the rule of three boxes); it wrote the text only when every test in rational numbers held. The trees of a piece come from the cuts by which its cells were found. Nothing about these searches enters the proof: Lean checks every test again, and a wrong number would be refused. The searches are not needed to write the texts and are not part of this folder.

## Same bytes, and a neutral head

All 86,168 files were written with this program from this data, by `make.sh all` and by `make_many.sh` with all names, and compared with the published list of SHA-256 sums of the Lean texts: 69,203 are the same. In the other 16,965 files a few words of a comment were taken out or replaced, with the same number of lines (a remark on the work or an hour stood there); everything else is unchanged. `data/neutral_sums.tsv.xz` gives their names and the SHA-256 of the text as it is written here. With the old words in place every one of them has the sum of the list too.

- In 16,943 of them it is a comment that Lean keeps inside the compiled file (`/-! .. -/` or `/-- .. -/`), so the compiled file of these modules does not have the published sum; its theorems and proofs are the same. The map says "stored head changed".
- In 22 of them it is a plain comment, which Lean does not keep. The map says "plain comment changed".

The heads of the files name the programs that wrote them first and their makers (`packgroup_cb_v15.py`, `cb_grp_v2.py` and similar). These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. In the map a question mark stands behind the option for the packages `T9PH2.CB.T13..`: part of them was compiled with two threads and without this option. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
