# Tests and joins of the near roots, out of their names

A program with two small tables. It writes 351,372 Lean files, all of the packages `MMN1B` (346,623) and `MMOK1B` (4,749) that hold no numbers of their own: a name says which box and which root, and the text follows from it. The records that these files test (names in `RecV1`, and `MMN1B.KW`) are written by `tubes-of-the-near-roots`.

    bash make.sh MMN1B.KB.B19o128x943o2048x279o512x1o128x1o2048x1o512xskip.R2Ch0V1 OUT

writes `OUT/MMN1B/KB/B19o128x943o2048x279o512x1o128x1o2048x1o512xskip/R2Ch0V1.lean`. For many files:

    bash make.sh NAMES OUT

writes the files of all names in the file `NAMES` (one a line).

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

`B19o128x943o2048x279o512x1o128x1o2048x1o512x` in a name is a box in three parameters (cube root of a small mass, second mass, cube root of T; in some kinds the square root of the third): centres 19/128, 943/2048, 279/512, half widths 1/128, 1/2048, 1/512. `R1`, `R2`: the number of an outer solution. Near it the inner problem has 104 classes of solutions (`KB`, `skip`) or 12 of another kind (`KE`, `KF`, `KL`).

* `..Ch0V1`, `..Ch1V1`, ..: the integer test of ten records each: every class has exactly one solution in its tube, and the class is excluded (`t0`, `t1`, ..);
* `..Sep0V1`, .., `..SepG0V1`, ..: the classes are pairwise apart, some rows of the table of pairs each;
* `..R1V1`, `..R2V1`: these tests put together to a piece of the covering (`piece`), under the condition that there are 120 classes;
* names with two boxes (`KJ..`, `F`, `KU`): the 104 classes of one box and the 12 of the other are apart on the common part of the two boxes, with the last four they are 120, and so the piece holds there.

Every test is integer arithmetic, checked by the kernel (`decide +kernel`).

## What stands where

* `program/make.py`: from the name to its form; puts the names of the boxes, and for a join the numbers of the common box, in their places.
* `program/joint.py`: the common part of two boxes and how it lies in each of them, whole numbers in units of 2^-60; where one box has the square root of the third parameter, the common part is covered by the next finer grid.
* `data/forms.json.xz`: 345 forms for 203 kinds of names. A form is a list of texts and of numbers of places.
* `data/names.tsv.xz`: every name with the number of its form among those of its kind.

## Where the tables come from

The files were written by several generations of small programs; which of them wrote which file is not known name by name. So the forms were read off from single files, and every name was given the form that has the SHA-256 of our list. The boxes themselves were found by the search that made the records.

## Versions

Python 3 and nothing else; any processor. All 351,372 files were written once by this folder and compared: every one has the sum of our list. A name takes less than a second, a thousand names two seconds. The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
