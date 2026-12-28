# Closed lifts of stored certificates, older forms

Each stored certificate describes a solution of six equations in six complex unknowns over a small box of three positive parameters: over every point of the box there is one inside a tube around a stated centre. It has two lifts, A and B; in lift B three coordinates (`d12`, `d13`, `d23`) have the opposite sign. A file of this folder says for one such lift (`P1CVD..` and `P1CVM..`: for one or several) that it is closed over the box: every end of a curve of solutions whose point belongs to this lift satisfies the relation `Red9At`, apart from three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). `GBR9.Red9At` is an implication that ends in `False`: with positive masses and the further properties that its premises list, there is no such end. The file says nothing about other solutions over the same box. In the words of the library this is `RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data false)` for lift A, with `true` for lift B; the set `CellDF` holds the points over the box whose coordinates are this lift of a solution inside the tube. The theorem is called `kill`. Some files say it for a part of this set only: the points with s = 1 where zeta is not 1 (`P1SZF..`, theorem `kill1`), the points where zeta is not 1 (`P1SZG..`, `P1SZN..`), the points where zeta = 1 (`PHZN..`, `PHZK..`, `PHZL..`, theorem `kill1`); zeta is `RCF2.zetap`.

These are texts, not a program: 11,058 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below `CoreTopFinalV41`.

## Kinds of files

* 4,188 files `P1CVS..`: one lift in pieces (`L..K..`) and the file that puts them together (`L..`).
* 910 files `P1CVD..` and 247 files `P1CVM..`: several whole lifts in one file (`G..`).
* 1,044 files `P1SZH..`: lifts at the edge s = 1, in pieces and put together.
* 1,771 files `P1SZF..`: lifts on the face s = 1, away from zeta = 1.
* 898 files `P1SZG..` and 363 files `P1SZN..`: lifts away from zeta = 1.
* 1,637 files `PHZN..`, `PHZK..`, `PHZL..`: lifts at zeta = 1, in pieces and put together.

Where a lift is split, `L..D` holds the numbers, `L..C..` and `L..K..` the parts, and `L..` the theorem.

## Size

About 9.5 GB plain, some 1 GB packed: 0.5 to 1.6 MB a file, 45 to 165 kb packed (measured on samples of three of the packages).

## Where the numbers come from

A search found boxes, start values, radii and test data in floating point; the texts were written by some ten small programs from its results. The programs are not in this folder.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored heads name the program that wrote the file and its maker. They are left as they are.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 11,058 files 1 stays. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
