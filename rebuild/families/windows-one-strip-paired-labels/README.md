# Windows of one strip: the paired labels

These are texts, not a program: 582,086 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list.zst` names them, `MAP.tsv` says what each kind of file states. They stand below `DTSBW.EdgeF1LastV13F`.

Packed they take about 13.2 KB a file (measured on 1,963 of them), about 7.7 GB together.

## What a file says

The region is cut into windows of one strip, the same windows as in `windows-two-stage-label-tests`. Only the points over the certified root of its record belong to a window (`CLSetTS`), not those over other roots with the same parameters. For some of them pairs of labels are treated here. A window, or a piece of it, has a folder with these files:

* `S1`: the first stage: the box, its tree, and for every leaf the results as Taylor models with integer coefficients, with the tests that they are right.
* `E.Data` (also `E<n>.Data`): the integers of the second stage: the steps of the calculation, the trees and the bounds for every leaf.
* `E.C<n>`: the tests of the second stage on some leaves, computed by the kernel.
* `E.Hok<n>`: these tests put together into one hypothesis.
* `WM`: theorem `kill` for the labels named in the file, for every base region whose points have a real positive ratio r_K = m4/m0 and the sign class "Mono" (premise `MonoGP3n`). The other theorems `kill` below have the same two premises.
* `KL<n>`, `KB<n>`, `KH<n>`, `KM<n>`, `KN`, `KQ<n>`, `PK`: theorem `kill` for a part of the labels, or for a piece or a column of a window, where a window was cut further.

`RestBoxKillAll B` says: no end of a curve of solutions with positive masses and with the further properties that `GBR9.Red9At` lists has its leading coefficients in the set `B` (`Red9At` is an implication that ends in `False`); three kinds of ends are set aside by the hypotheses of that definition (`RG.SpecV2`) and treated elsewhere.

`CLEBW1.EBSh` holds the parts of the data that are the same in all windows.

## Where the numbers come from

They were searched. A program halves the box of a window until the integer test that Lean makes says yes, and writes the text. One window takes one to two processor minutes, the hardest several.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 582,086 files 90,129 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
