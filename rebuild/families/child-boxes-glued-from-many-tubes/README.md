# Child boxes, each with one tube glued from many

These are texts, not a program: 20,507 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorem of `HPAM2FaceAMClosedV1`.

## What a file says

A child box is a rectangle in two real parameters; its name gives its place, for instance `b12c2r42bbdbqb`. It is cut into some hundreds of small boxes, the leaves. Over each leaf a few tubes are given: sets around approximate solutions in which the equations have a solution for every pair of parameters. The files of a child box follow each other: `_DP<number>` and `_D` hold the data, `_K<number>` the tests and what follows for the leaves, `_G` the result for the whole child box.

## Where the numbers come from

They were searched, not derived.

## Size

Estimated from eight compiled files: a part `_DP` holds some 1.7 million digits and takes 0.73 MB packed, which makes about 1 GB for all texts; the other kinds add little.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## What does not repeat to the byte

Not tested for this folder.
