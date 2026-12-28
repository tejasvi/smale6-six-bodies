# Boxes along a path of solutions

A program with its table. It writes 421,387 of the 424,101 Lean files of the packages `RCB00` to `RCB40`: 415,953 boxes, and for each of 2,717 paths the two files that join them. The other 2,714 names (`texts.list`) are texts: paths that were cut shorter afterwards, a few with other steps, and `RCB40`. For 64 of them, the joined files `Window` of single legs (`data/other_form.txt`), `make.sh` says so and writes nothing.

    bash make.sh RCB07.HOC41.P1323TubeData OUT

writes all files of path 1323: `OUT/RCB07/HOC41/P1323X1RUp/Box0.lean`, .., `P1323X1RDn/Box0.lean`, .., `P1323TubeData.lean` and `P1323X1RPathC.lean`. One call a path is enough; a call with the name of a box writes only the leg of that box. Two more files come out, `P1323X1RUp/Window.lean` and `P1323X1RDn/Window.lean`: the boxes of one leg joined by themselves. The theorem uses such a file for a few legs only; these go out as texts, and the program leaves them out. Several calls may write into the same folder at the same time: every file is put in place whole. `RCB07` is only the group in which the path was built.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

The equations with one real parameter c have some thousand solutions at c = 2; `data/start_solutions.txt` has one a line, with 45 digits. A path follows one of them from c = 2 up to 1000 (`Up`) and down to 1/10000 (`Dn`), by boxes. A box holds, as integers in units of 2^-128:

* its centre `c~` and half width `h`;
* `Pp`: the solution as a polynomial of degree 10 in c, for 22 real unknowns; `Yp`: an approximate inverse of the linear part, as a polynomial of degree 5; `r`, `K`: radii before and after one step;
* `box_ok`: the kernel checks one test in integer arithmetic. For every c in the box there is exactly one solution within `r` of the polynomial;
* `hull_ok`, `sat_ok`: rational bounds of the solution on eight parts of the box, and a test on them. In 17 legs some boxes need 16 to 256 parts until the test passes; `data/parts.tsv` holds the numbers of parts, box by box (`program/hull_parts.py` makes the bounds again). It also holds one leg of which only the first boxes are used (a minus sign at the end), one that was followed with another setting for very short steps, and one with a smaller first step.

`TubeData` and `PathC` join the boxes of both legs: neighbours belong to the same solution, and the bounds are given over common intervals of c.

## Why the bytes come out

All numbers are computed with ball arithmetic of 256 bits and with whole numbers; the steps (how wide the next box is) depend on these numbers alone. No floating point library is involved, so the texts do not depend on the computer.

## Versions

Python 3 with python-flint 0.9.0 (FLINT 3.6.0); tried with Python 3.14. A path takes 2 to 15 minutes on two processors (one leg on each), a few paths up to half an hour; that is 1 to 3 seconds a file.

Tested on 70 paths drawn over the 35 groups, two of each, 9,252 files, and by a second hand on 24 more paths, 2,633 files: every one had the sum of our list. After that all 421,387 files were written with this program on two sets of machines and compared: every one had the sum of our list.

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
