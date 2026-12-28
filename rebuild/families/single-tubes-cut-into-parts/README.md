# Single tubes, cut into parts and excluded

These are texts, not a program: 16,911 Lean files of the package `C13PZ` (`texts.list`), and seven files of general theorems, not written by a program (`library.list`). Each has its SHA-256 in the list of the Lean sources; `MAP.tsv` says what a file states. They belong to input 33 and are used by the trees of the package `LBHPT`.

Packed the texts take about 0.22 GB, some 13 KB a file (0.86 GB plain).

## What a file says

In `LBHPT` a region of masses is given by finitely many linear inequalities, and the solutions of the equations over it are enclosed in *tubes*: a certificate with a polynomial centre and radii around it, over a box of masses. For the tubes in this package the test that shuts a tube fails with its own certificate, because the radii are too large. So the box of masses is cut into parts, every part gets a new and finer certificate, and the parts are put together again.

A name is `C13PZ.<region>.K<tube>` with one of these ends:

* `D<i>`: the new certificate of part i, as integers (units of 2^-64), and the check of it by the kernel (`cert_ok`);
* `Q<i>`, `Q<i>p<j>`: the test of part i by boxes, whole or piece j of it: straight-line programs over the masses, evaluated with integer bounds;
* `D<i>L<j>`, `L<j>`: the test of part i, or of the whole tube, on a leaf j: a small box of masses, with the mirror images of the solution;
* `O<i>`, `S<i>`: the result for part i, carried over from the new certificate to the certificate of the whole tube (`out`);
* `W`: all parts together, by cuts of the box of masses along its three axes (`whole`);
* no end: the statement that the tree in `LBHPT` uses (`kill`): over the masses of the region no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its point in this tube or in one of its five images under the symmetries (`Kill6`).

## Where the numbers come from

The new certificates and the boxes of the tests were searched: polynomials fitted in floating point, rounded to integers, and the same integer test tried that Lean makes; a part that failed was cut again. The texts hold everything that Lean needs.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1; compiled with `--threads=1 -DElab.async=false`.

## What does not repeat to the byte

Nothing known for the texts.
