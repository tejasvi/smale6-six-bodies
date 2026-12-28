# Leaves near a corner in two charts

These are texts, not a program: 27,104 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorem `D3ASM1.LastThmR23`. 2 more files of the family hold definitions and general lemmas; they are in the library.

## What a file says

Near a corner of the region the equations are written in two charts, `A` and `B`. The part of the region that belongs to a chart is cut into boxes in three real parameters. `LHBB1.LHBLeaf.<number>` holds the certificates of sixteen boxes: approximate solutions as polynomials of degree two in the parameters, an approximate inverse of the linear part, radii, all as whole numbers; long rows of them are packed into single numbers. `LHBB1.L3SALChk.<number>` and `LHBB1.L3SBLChk.<number>` hold further tests of the same boxes. All tests are evaluated by the kernel (`decide +kernel`).

## Where the numbers come from

They were searched, not derived. The head of each file names the record file from which it was written.

## Size

Estimated from the numbers in three compiled files: a file `LHBLeaf` takes some 0.23 MB packed, all together about 3.1 GB. Nearly all of it are sixteen numbers of 97,536 binary digits a file; they are rows of 762 places of 128 binary digits, each place moved up by 2^127, so a program that takes them apart would save about half.

## Heads

The stored head of the files `LHBB1.LHBLeaf.*` ends with the place of the record file ("Records /.. .jsonl (..)"); a neutral line may take its place (stored head changed).

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled one file at a time with `--threads=1 -DElab.async=false --tstack=1048576`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## What does not repeat to the byte

Not tested for this folder.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 27,106 files 2 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
