# Tubes around single solutions up to infinite mass ratios

A program with its tables. It writes the 8,904 Lean files `LBHCRB.*` of input 33, byte for byte.

## What the files say

The masses are 1, m1, m2, m3. Ten polynomial equations (`NKTube.SF.rowsA`, a file of the library) have ten complex unknowns: d0, d1, d2, d3, one for each of the four masses, and R01, R02, R03, R12, R13, R23, one for each pair. A solution that moves with the masses is followed over a whole region, which is cut into boxes: a box is a product of three intervals in x1, x2, x3, and each mass is a constant times whole powers of them. The region: m1 from 1 to 4.17, m2/m3 from 0.075 to 1 and m1/m2 from 0 to 0.22 for most of them; some reach m1/m2 = 1 or use other axes, for instance m1 m2/m3 in place of one ratio. Boxes in which m3 stays below 256 are left out. A box may begin at x = 0: there a ratio of masses is infinite, and the exponents of the unknowns are chosen so that the scaled equations go on to that end. 827 solutions are treated, one after the other, some of them in two or more parts of the region, together 857 trees of boxes; the name of a file is the name of the search, the name of the solution and a number.

A file holds up to 25 certificates of one solution, one for each box: a polynomial of degree 6 in the box coordinates for each of the ten unknowns (`uPolys`), scaled by a constant and whole powers of x (`ucR`, `ucI`, `E`), an approximate inverse of the matrix of derivatives with entries linear in the box coordinates (`ys`), radii (`rd`) and bounds (`ell`). The kernel computes a test on each of them, `checkNK` or `checkNK2`, and it answers yes (theorems `cert_ok`). The theorems `NKDSharp.V1.checkNK_sound` and `NKDSharp.V2.checkNK2_sound` say what that means: at every point of the box the scaled equations have exactly one solution whose real and imaginary parts lie within `rd` / 2^64 of the polynomials, and it lies within `ell` / 2^64 of them.

That the boxes fill the region is not said here; the files that use these certificates put them together.

## The tables

A certificate has some 2,000 whole numbers, and all but twenty follow from its box and from the solution at the centre of the box; they were computed in double arithmetic, and the program computes them again, digit for digit. So the tables hold only

* `data/solutions.tsv`, one line a tree: its name, the version of the test, the kind of steps, the kind of box (`data/boxes.tsv`), one point of the masses with the solution there, and the tree of boxes. The tree is a word: the boxes in the order in which they are taken from a stack, `0`, `1`, `2` for a box that is halved in x1, x2 or x3, `c` for a box with a certificate, `o` for one without. A box gets its number when it is made, and certificates are written in the order of these numbers, 25 to a file. The last field is the name of the solution in the comment, where it differs from the name in Lean;
* `data/radii/<solution>.xz`: for every certificate its number, the ten radii and the ten bounds;
* `data/single/<solution>.xz`: for four solutions (60 files) the boxes one by one. They came from another search, whose states at the centres ended on other last digits; so these lines hold the box, the changes of the state in units of the last place, and the few differences of the coefficients that remain;
* `data/head.txt`: the comment at the head of a file, and `data/sums.tsv.xz`: SHA-256 of every text.

That is some 4 KB for a file of 1.3 MB. The boxes were found by a search that is not part of this folder. Nothing depends on it: Lean checks every certificate, and the files above check that no box is missing.

## Use

    bash make.sh LBHCRB.rbV_Z0001C0 out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer, no other library) and a C compiler have to be there. `make.sh` compiles `program/numbers.c` and `program/glibc_steps.c` into a temporary folder and runs them: the solution is followed by small Newton steps from the given point to the centre of the region and along the tree to the box, then to 343 points of the box; the polynomials are least squares fits. One file takes two to four seconds, all of them some three hours of one processor. `program/cert_text.py` puts the text together.

Every text is held against `data/sums.tsv.xz` as it is written; if one differs, the program says its name and ends with 1.

## Same bytes on another machine

The numbers are plain double operations in a fixed order; the quotient of complex numbers is written out in `program/numbers.c`. The length and the logarithm of a complex number end on other last digits in other editions of the C library; `program/glibc_steps.c` holds their steps as the GNU C Library 2.43 takes them. That file alone is under the LGPL, version 2.1 or later; its head says where the steps come from and what was changed. From the C library come `pow`, `exp`, `log`, `log1p`, `atan2`, `sin`, `cos` and `log2`; those of the GNU C library 2.41 and 2.43 give the same digits on a processor with fused operations (since about 2013). With another library or on an older processor last digits can differ, and then the program says so.

## Heads

The comment at the head of a file names the programs that printed it; these short names have no other meaning.

## Compiling

Lean 4.35.0 with `-DElab.async=false`. A file reads nothing but its imported module and starts no program. The only axiom used is `propext`; each file prints that at its end.
