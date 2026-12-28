# Windows of one strip: tests in two stages

These are texts, not a program: 421,285 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list.zst` names them, `MAP.tsv` says what each kind of file states. They stand below `DTSBW.EdgeF1LastV13F`.

Packed they take about 0.13 KB a file (measured on 10,000 of them), about 0.05 GB together.

## What a file says

The region is cut into windows. A window is a sub-box of one cell of a stored record (`P<line>_<i>_<j>_<k>`) and a range of the last coordinate (`_W<n>`, `_G<n>`, `_F<n>`). Only the points over the certified root of that record belong to it (`CLSetTS`, on the partner side `CLSetTSneg`), not those over other roots with the same parameters. For a window there are up to four kinds of files:

* `..D`: its box, the tree of the first stage, and for every leaf the results of the first stage (Taylor models of a few functions with integer coefficients). Tests in the kernel show that the results are right.
* `..X`: the same results once more as plain integers, and the boxes of the leaves of the second stage. This file imports little, so that the next ones are light.
* `..C<n>`: the test of the second stage on some of these boxes. The kernel computes it and it answers yes: on every leaf one of the formulas excludes every label.
* the file without a letter: theorem `kill`.

`RestBoxKillAll B` says: no end of a curve of solutions with positive masses and with the further properties that `GBR9.Red9At` lists has its leading coefficients in the set `B` (`Red9At` is an implication that ends in `False`); three kinds of ends are set aside by the hypotheses of that definition (`RG.SpecV2`) and treated elsewhere.

The other files put windows together to lines and strips.

## Where the numbers come from

They were searched. A program makes the first stage in integer arithmetic, halves boxes until the second stage says yes, and writes the text.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
