# Classes of solutions near a double pair, sheet by sheet

These are texts, not a program: 152,887 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below the theorem `D3ASM1.LastThmR23`. Twenty more files of the same family hold definitions and general lemmas; they are in the library.

## What a file says

The equations are written in one chart with ten complex unknowns and three real parameters. The solutions over the region fall into classes, numbered in the names: `Ls39` is class 39. Each class is followed box by box over pieces of the region. The letter behind `L` names the piece: none, `a`, `b`, `e` the pieces near the start, `s` the large layer outside of them, `x` and `z` the joins.

* `T<number>` holds the certificate of the solution over one box: centres of the ten unknowns as polynomials of degree two in the parameters, an approximate inverse of the linear part, radii, all as integers. The tests are evaluated by the kernel (`decide +kernel`). They say that for every parameter of the box a solution lies inside the discs.
* `U<number>` takes larger radii for the same box: inside the larger discs there is no other solution.
* `P<number>` compares 22 pairs of boxes that touch: on the common part both certificates speak of the same solution.
* `Sheet` puts the boxes of a class together: they cover the piece of the region, and their solutions join to one sheet. Large sheets are split: `SData` holds boxes, neighbours and the tree of cuts, `STab` or `TTab` the test that all other pairs are apart, `SR<number>` the rows for 48 boxes each. Sheets of middle size have `SheetBase` and `HC<number>` instead.
* `Kill` says of every solution of the sheet that one complex quantity (`EtilU`) lies in a triangle whose size depends on the parameters only: the property `TriHoldQ`, three real inequalities.
* `Lx<class>.Union` and `Lz<class>.Union` join the sheets of one class over neighbouring pieces to one record. For the largest class the facts at the common face are split into the files `H<number>` and `HAll`.

## Where the numbers come from

They were searched, not derived. A program follows a known solution by Newton's method to the middle of the box, takes the first and second derivatives with respect to the parameters, an approximate inverse of the linear part, rounds everything to integers and looks for radii with which the exact integer test passes. Where it fails, the box is halved.

## Size

One certificate `T` has some 1,800 long integers with 41,000 digits, a file `P` some 16,000 to 19,000 digits, many of them repeated from the certificates, a file `U` some 500. By this count all texts together take some 1.4 GB packed; that is an estimate from the digits in fifteen files, not a measured size.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled one file at a time with `--threads=1 -DElab.async=false --tstack=1048576`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of the 52 files `C147DBE1.Lx<class>.Union` ends in a remark in brackets with a short name and a date; a neutral line may take its place (stored head changed). For the files `Lx<class>.Union`, `Lz<class>.Union` and `Lz<class>.H<number>` Lean stored warnings, and with them the place of the text, so their compiled files have other sums elsewhere; statements and proofs are the same.

## What does not repeat to the byte

Not tested for this folder.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 152,907 files 2,259 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
