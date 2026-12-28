# Large search trees, in pieces

These are texts, not a program: 72,414 Lean files of the package `E1FLK`, each with its SHA-256 in the list of the Lean sources. They stand below the closing file of input 3 (`CoreTopFinalV41`). Together the texts have 14.4 GB, packed 2.4 GB.

## What a file says

A certificate of the package `GCPL` can hold two solutions that come close to each other. A file of `E1FLK` closes such a pair on one cell: no curve of solutions with positive masses ends there, apart from three kinds of ends that other files treat (`RG.RestBoxKillAll`; the page of the folder `kills-of-certified-discs-light-chart` says it in full). For this the box of the certificate is halved again and again, and every leaf of this tree names a whole-number test that closes its piece. Trees with more than 200 leaves are cut into files. For one tree `X = E1FLK.<root>_am<n>q<m>`:

* `X_d`: the cell, the polynomials and the kind of the certificate, as digits, and the check of these data;
* `X_t1`, `X_t2`, ..: sub-trees, about 90 leaves a file at most (24 or 60 in some runs), and the check of each by the kernel;
* `X`: the whole tree out of its sub-trees, and the statements `c<k>_p` and `c<k>_m` for both signs, the same as in a file that is not cut.

2,815 trees are here; the other 91 stand in the folder `large-search-trees-second-part`. 16 trees with numbers from 9151 on are copies under a new module name, because the number of the old one stood twice; of a copy only the file that is loaded and one sub-tree are here.

## Why texts

A search of some minutes up to 80 minutes stands behind each tree, and its last digits depend on the processor. The program is `emit_lp` in the folder `kills-of-certified-discs-light-chart`.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, compiled with `-DElab.async=false`.

## What does not repeat to the byte

Nothing known for the texts.
