# Boxes of the two free masses: every window closed, and the windows cover the box

These are texts, not a program: 100,452 Lean files of the package `MBX`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. Packed they take about 3.3 GB together (measured on 600 neighbouring files: 33 KB a file).

## What a file says

The plane of the two free masses is cut into boxes; `m25p13` in a name is the number of a box in both directions, `m` in front of a number: minus. Over one box all windows (a piece of the masses, an interval of T, a disc for the first unknown) that a real solution could lie in are listed and closed one after the other. The certified discs, the separations of two solutions, the blocks where twelve solutions meet and the tiles at singular solutions come from other packages; here they are put together:

* `<box>_A`: the list of the windows, as integers in units of 2^-30;
* `<box>_P1`, `_P2`, ..: the covering. A tree cuts the box into pieces; in every piece the kernel computes that the windows of the list leave no gap;
* `<box>_Q1`, `_Q2`, ..: one theorem for each window: it is closed (`UClosedU`). No point of the kind that the theorem has to exclude lies in it, as long as the first unknown of the point is the only root of its own equation in a rough tube around the window; that it is the only one is part of the tests in the files P;
* `<box>_RF0`, .., `_F1`, .., `_R0`, ..: the closed windows of the box as lists that the file above reads.

## Where the numbers come from

A program walked through the finished discs and tiles of a box, looked for a covering of each window by them, and wrote down which certificate closes which window. The covering is a search over finished certificates; no solution is computed here.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
