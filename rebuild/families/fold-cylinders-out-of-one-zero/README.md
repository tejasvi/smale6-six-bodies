# Fold cylinders, each out of one zero

This folder writes 22,763 Lean files, `FoldCyl_...`, byte for byte: all files of 140 fold cylinders with 371,388 certificates. They are used in input 35.

## What the files say

The equations are seven polynomials in seven complex unknowns with two real parameters x2 < x3. Near the line x2 = x3 they are written in scaled coordinates (a chart): `CppS` with s = x3 - x2, or `R` with s^2 = x3 - x2. In places two zeros of the seven equations meet there. Such a place is a fold, and Newton's method fails at it.

A fold cylinder goes around a fold: a box in x2 and s, times a rectangle for one of the seven unknowns, q (number `dc`). For given x2, s and q the six other unknowns are solved from six of the equations (all but number `dr`), and that works through the fold. The cylinder is cut into boxes in x2, s, Re q, Im q; its four faces, where q lies on the edge of the rectangle, are cut into boxes of their own.

A box has a certificate (`FoldBoxCert`): for the six unknowns polynomials of order 2 in the four variables of the box, an approximate inverse of the derivative at the centre, a small and a large radius, six scales. The kernel computes its test (`checkFoldBox`):

* at each point of the box every zero of the six equations in the wide tube around the polynomials lies in the narrow one;
* and by its kind: a solution of the problem cannot lie there (kind 0, 325,603 boxes); or the box is its own mirror image, and at a solution there the unknowns W2 and W3 are real (kinds 1 and 9, 17,921 boxes); or the seventh equation does not vanish there, so that there is no zero at all (kind 2, 27,864 boxes, among them all boxes on the faces).

The files of a cylinder `<name>`:

* `<name>_L...`: up to 40 certificates, each with its test;
* `<name>_S...`: that the narrow tube of a box lies in the wide tubes of all boxes it meets, inside and on the faces;
* `<name>_Tree`: the five trees of boxes: they fill the cylinder and its faces, and all certificates pass;
* `<name>_Box` (30 cylinders): the box of each certificate lies in its place in the tree, a help for the files `S`;
* `<name>_Final`: all together, `checkFoldCyl cyl = true` (in the 17 cylinders with boxes of kind 9 `checkFoldCyl9 [] cyl = true`). From it the library proves that the tube of the cylinder is a neighbourhood of every zero in it (for x2 and s inside their intervals), and that at every solution of the problem in it W2 and W3 are real.

`FoldCyl_XCA` and `FoldCyl_XCB` are small cylinders in one file each. `MAP.tsv` has a line for each kind of file.

## How to call it

```
bash make.sh FoldCyl_H3cp_L000 OUT       # one file
bash make.sh --all OUT 16                # all files, 16 groups side by side
bash make.sh --names                     # the names of all files
```

A file takes about half a second. All files together are 3.5 GB; writing them takes half an hour of one processor.

It needs Python 3.13 or newer, no other package, and a processor that has a fused multiply-add (nearly all since 2013); it reads nothing outside this folder. (Older versions of Python 3 have no `math.fma`; with them the program gives the same files, but much more slowly.)

## The tables

`data/cylinders/` has one ZIP archive for each cylinder, 9 MB in all; the head of `program/cylinder.py` says what is in it. A certificate has 277 whole numbers, all scaled by 2^80. The box follows from the trees. The 252 numbers of the polynomials and of the inverse follow from one zero at the centre of the box, which Newton steps find. Their last digits depend on where the steps start, and that follows from the tree as well: a cut hands a start on to its two halves, either the zero at the centre of the parent, or the constant terms of the parent's certificate (where the parent had been a finished box and was cut later), sometimes the parent's own start. So a cylinder needs the numbers of ONE start, and one letter for each of its cuts. `program/cylinder.py` walks down the trees in this way, and `program/fold.py` computes a certificate.

The table keeps besides:

* the two radii of each box, and its scales: for 27,589 boxes these are the sizes of the unknowns, the others share 23,027 lists. The search had found them by trial;
* for 503 boxes in 17 cylinders the way of the start is not known, and for six small cylinders (621 boxes) the first start was not kept. There the program starts nearby, and the table holds what has to be added to the last digits of the 252 numbers.

The search that found trees, radii and scales is not needed here and is not part of this folder: Lean checks every certificate again, and wrong numbers would be refused.

## The same bytes on every machine

The numbers are computed in floating point. When the certificates were made, numpy did this, and there the last digits depend on the order in which its library for linear algebra multiplies and adds; that order is another one for each kind of processor. `program/steps.py` writes the order out in single operations of double precision (sums, products, quotients, `fma`), for the two kinds of inner loops that were in use: with AVX-512 (10 cylinders) and without it (130 cylinders). So no library and no processor has a part in the digits.

**22,763 of 22,763 texts came out with the SHA-256 of our list.** We compared all of them three times: on an AMD processor with Python 3.14.4 and with Python 3.13.5 (Debian 13), and on an Intel processor with Python 3.13.5.

## Compiling

The files import other modules of the library and of this folder. While Lean compiles them it reads only what they import and starts no other program. Lean 4.35.0.
