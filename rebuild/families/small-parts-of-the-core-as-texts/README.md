# Small parts of the core of input 3, as texts

These are texts, not a program: 4,006 Lean files, 0.1 GB unpacked, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorem `CoreTopFinalV41`; the 31 files `EKT0` stand below `X12HD.Dg39_3a521155`.

## What a file says

* `EKPV`: solutions along the pole curve that are excluded by the signs of the masses and by sizes, over both lifts.
* `EKT0`: bounds over a whole box that exclude the special lifts on the rows of the fold.
* `P55Qd`, `P55Y`: near an end of the pole curve a solution is cut into finer parts; the first kind bounds the distance to the limit point from below, the second excludes parts as records of their own.

The groups of three solutions in one chart (`EKTQ`, `EKT3`), which belong to the same core, are written by the program folder `three-solutions-in-one-chart`.

## Where the numbers come from

They were searched in floating point (Newton's method from a known solution, polynomials fitted around it), rounded to integers, and accepted only when the exact integer test passed. Nothing about the search enters the proof. A new search would give other last digits and prove the same statements, so the texts themselves are given here.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 4,006 files 1,257 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
