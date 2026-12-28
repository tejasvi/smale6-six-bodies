# Windows of two strips: the paired labels

These are texts, not a program: 252,994 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `RCSA1.E1OfDiagV1`.

Packed they take about 10.6 KB a file (measured on 1,921 of them), about 2.7 GB together.

## What a file says

The region is cut into windows of two strips. Only the points over the certified root of its record belong to a window (`S2SetTS`, `S3SetTSN`), not those over other roots with the same parameters. For every window some pairs of labels are treated here, the others in other packages. A window has a folder with these files:

* `S1`: the first stage: the box, its tree, and for every leaf the results as Taylor models with integer coefficients, with the tests that they are right.
* `E.Data`: the integers of the second stage: the steps of the calculation, the trees and the bounds for every leaf.
* `E.C<n>`: the tests of the second stage on some leaves, computed by the kernel.
* `E.Hok<n>`: these tests put together into one hypothesis.
* `WM`: theorem `kill` for the labels named in the file, at every point that satisfies `MonoGP3n`.

`RestBoxKillAll B` says: no end of a curve of solutions with positive masses and with the further properties that `GBR9.Red9At` lists has its leading coefficients in the set `B` (`Red9At` is an implication that ends in `False`); three kinds of ends are set aside by the hypotheses of that definition (`RG.SpecV2`) and treated elsewhere.

The files `SCEB1.J..` put windows together to lines.

## Where the numbers come from

They were searched. A program halves the box of a window until the integer test that Lean makes says yes, and writes the text. One window takes one to two processor minutes.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 252,994 files 90,426 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
