# Small files of four packages, as texts

834 Lean files of the packages `Q2PK`, `Q12R`, `Q49FK` and `Q12MR` that no program folder writes and no other folder holds. They are given as texts, 14 MB packed.

* `MAP.tsv`: one line a kind of file, with its list of names (`names/`), the theorem above it and what a file says.
* `texts.list`: all names, one a line. The module `A.B.C` lies at `A/B/C.lean` in the packs.

## What the files say

* `Q2PK.<chart>.Sem..`, nine charts: the equations of a chart are given as a program without loops. A theorem says that one step of it has, for all unknowns and whenever the first three inputs are the three parameters, the value of a certain expression (`semAt .. = ...eval ..`). `...D` writes the expressions out node by node, `...N<number>` proves the steps one after the other, `SemK<number>`, `SemSmall` and `SemF` state the outcome for the outputs of the program.
* `Q12R.TB.x..`: the table of the 84 monomials up to degree 6 on one sub-box. The command `mktab` (`Q12R.TabV2`) writes it as a list of numbers while Lean compiles; the kernel computes the table again and finds the same list (`.._ok`).
* `Q12R.BrD1`, `BrP`, `DiscM`, `DiscS`, `DiscS4`, `DiscS5`, `EndB`, `KillB`, `OutK`, `OutW`, `RowsQ`: from a sentence about the numbers of a tube to the statement that no end of the family lies over it. Some keep the condition that they need as a hypothesis; the files above supply it.
* `Q12MR.KillR`: the same for a tube whose tree of tests uses the regular program in the ordinary scale.
* `Q49FK`: two unions of zeros over boxes of masses have the same zeros over every common mass of two parts (`both`), for the parts that the statement does not leave out; a few files prove one direction only and say so. `PS..`, `PT`: the pairs of parts with a common mass; `V..`, `C..`: exact tests of them by the kernel; `J`: the result.

## Sums

Every text was taken from the pack that holds it and had the SHA-256 of the published list of Lean sources. In two files (`Q12R.BrD1`, `Q49FK.E1S_PW`) the head comment was made neutral afterwards; the table of sums beside the packs has their new sums. The code is the same.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The files read no data and start no programs.
