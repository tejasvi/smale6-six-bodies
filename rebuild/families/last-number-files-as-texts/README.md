# The last number files

These are texts, not a program: 19 Lean files, each with its SHA-256 in the list of the Lean sources. `names/cut-1.txt.zst` names them. (The pack holds 40 files, `names/last.txt` names them all; the other 21 count in the folder last-names-as-texts-2.) They are number files (`..RecV1`) like those that the folders number-files-of-boxes-with-up-to-120-tubes and number-files-of-boxes-with-120-tubes write with a program, and they are used in inputs 24 to 27.

## What the files say

Near each of two roots of a limit equation the solutions of a system of polynomial equations fall into 120 classes. A number file belongs to one small box of the three parameters and holds a tube for each class: a polynomial in the parameters for every unknown (coefficients as whole numbers, in hexadecimal digits), an approximate inverse, radii, tests, and keys that tell two tubes apart. Whether the numbers are right is decided in other files, by the kernel.

## Why texts

* The 19 files, all of `NPBS3C` and `NPBS3P`: with the settings that we know the program finds 102 to 118 of the 120 tubes there and stops.
* The other 21 files of the pack: six more of this kind; eleven of `NRL1`, for which the program writes a file that says the same, but some of its last digits are other ones; and four of `NPBS3C` and `NPBS3P` of which we did not find how they were made.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Comments

The comment at the head of a file names the writing program, its maker and the record by short names. These names have no other meaning.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 40 files 19 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
