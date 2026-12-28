# Discs around one double root

These are texts, not a program: 122,623 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `HREST.ClosedAllV1 and CoreTopFinalV41`.

Packed they take about 3.0 KB a file (measured on 3,969 of them), about 0.4 GB together.

## What a file says

Beside a curve on which two roots of an equation meet, a band of the region is covered by discs. One file treats one disc:

* `B_c`: the disc (type `RootDisc`), rational numbers.
* `V_c` and `Vp_c`: two lists of rectangles that belong to it, rational numbers.
* `P_c`: a list of pieces, with the coefficients that each piece uses.
* `s0_c` to `s11_c`, `sg_c`, `cv_c`, `q0_c` and so on: tests of these numbers, computed by the kernel (`decide +kernel`).
* theorem `leaf_c : DiscKillR B_c`, by `RHOEM.LB2R.discKillR_of_parts`. This statement is what the files above use.

The files `RHOEM.IsoBind..` take the certificates of the band: each lies inside one of the discs, so no end of a curve of solutions has its block in the set of the certificate or in the conjugate set, apart from the kinds that other files treat (`RG.RestBoxKillAll`). The others are the band as a whole and the library.

## Where the numbers come from

They were searched: a program covers the band by discs, makes the same tests in exact arithmetic, joins neighbouring discs where the tests allow it, and writes the text.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
