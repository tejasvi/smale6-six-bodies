# Certificates with four parameters

This folder writes 15,746 Lean files, all modules `I23PL.<unit>.L<number>`. They are used by the family `I23PH` and the families `I23K..`, below the module `CoreTopFinalV41` (input 3). Every file comes out byte for byte.

## What a file says

Six polynomial equations in six complex unknowns depend on four real parameters (six charts, six systems: `data/chart_rows.txt`). A file holds up to 24 certificates, 372,787 in all files together. A certificate is a box of the parameters with a tube around one solution, in whole numbers with the unit 2^-80:

* `<name>_S`: middle and half widths of the box (`pc`, `h`), the centres of the unknowns and their slopes in the parameters (`cR`, `cI`, `V`), the radii (`rR`, `rI`), and an approximate inverse `Y` of the derivative, written as a real matrix with 12 rows;
* `<name>_Z`: a second matrix, the inverse of `Y`.

Its theorems, all decided by the kernel (`decide +kernel`):

* `<name>_sk`: the tube test `kcheckA` answers `true`; `<name>_sz`: the test `zinvOK` answers `true`, so `Y` is one to one. By a theorem of the library (`kcheckA_exists_unique`) the equations then have exactly one solution in the tube for every point of the box;
* `<name>_n0`, `_n1`, ..: `nzA j`: the unknown number j is not 0 anywhere in the tube; `posG e`: the real part of the expression e is positive there;
* `<name>_kS`, `<name>_kF` (in many certificates): the same test `posG` for an expression that excludes the tube, or its mirror image.

The names tell the place of the box in the search; the last eight characters are the beginning of the checksum in the comment above.

## How the texts are written

1. `data/units.zip` has one member for each unit. It holds for each certificate its name and checksum, middle and half widths of the box (as they stand in the comment), a start value of the solution with 16 binary places, and the radii.
2. `program/root_numbers.py` finds the solution at the middle of the box with Newton's method, its slopes and the inverse of the derivative, in fixed-point arithmetic with whole numbers (200 binary places), and rounds them to the unit. `Z` is the inverse of the rounded `Y`. Nothing depends on the processor or on a library.
3. The numbers in the proof were computed at the time with 50 decimal digits and a derivative by differences. The centres agree with the computed ones in all but 360 certificates, `Z` everywhere; slopes and inverse differ in every tenth number by a few units. These differences stand in the table too. So the file comes out byte for byte.
4. `program/tube_texts.py` prints the file.

Nothing about the search has to be trusted: the theorems say only that the exact tests pass.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`. It needs Python 3.9 or later and nothing else. For many files:

```
python3 program/write.py --all OUT 8             # all files, 8 at a time
python3 program/write.py --sums LIST 8           # LIST: module TAB SHA-256; compares, writes nothing
```

A file takes a third of a second to half a second, all together some two hours on one processor. All 15,746 files (3.7 GB) were written once in this way and compared with the list of the Lean sources: every SHA-256 is the same.

## What Lean reads while it compiles such a file

Nothing but the imported modules (`ISO23SL.RowsV2`, `ISO23SL.KillTreesV1`, `ISO23SL.WinTreesV1`, `HA1.GK.KrawAAEx`, `HA1.GK.NzA`, `HA1.GK.PosG` of the library). Command line option: `--threads=1`.

## Heads

The stored heads name the maker of a file, the program that wrote it and the name of its input table, nothing else.
