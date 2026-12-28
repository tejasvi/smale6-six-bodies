# Certificates beside a pole, with their packed numbers

A program that writes 73,387 Lean files of input 3, each byte for byte as it was compiled: 31,242 large certificate files (`names/certificates.txt.xz`)
and 42,145 files with long lists of numbers (`names/lists.txt.xz`).

## What such a file says

A certificate describes one root of the equations over one box of three parameters: the box, a start value of the root, an approximate inverse of the
matrix, and radii. A root has two lifts, A and B. Beside a pole of the chart a lift is excluded by a tree of simple tests: the box is halved until one
test holds on every piece. A file `PCJC<wave>.<box>` treats the certificates of one box module of the common library. It holds, for every root R of the box,

| part | what it is |
|---|---|
| `R_L.L` | a definition: eleven Taylor polynomials of the root with their errors, each packed into one long integer |
| `R_0.k0`, `R_1.k1`, .. | kernel checks of parts of the tree on these numbers (`decide +kernel`) |
| `R.all` | the check of the whole tree, put together from its parts |
| `c<n>_in` | a kernel check that the eleven quantities of the certificate `c<n>` lie in the list `R_L.L`, within its errors |
| `c<n>_A`, `c<n>_B` | the statement: the lift A, the lift B of the root is excluded over the whole box, for the mass ratio m4/m0 from 1/19 on |

A root whose tree is large, or that several files use, has files of its own: `<PACKAGE>.<R>_L` is its list, written by this program. The parts of its tree
are texts: for the packages `PCHY`, `PCJY`, `PCDY` and their like in the folder `poles-light-as-texts`, for the packages `DSgn..` and `PCWW..` in the
folder `short-files-of-many-kinds`. Nothing in a list has to be believed: `c<n>_in` compares it with the certificate in the kernel.

## What "excluded" means

The statement is `RG.RestBoxKillAll B` for a set B of points: for all positive masses there is no end of a curve of solutions (type
`UnscaledCell147CurveEnd`) whose point lies in B, apart from ends in three classes that are treated elsewhere (`CBG1.AnyIso`, `Rc0cR1.MonoACond`,
`RG.EqCubesAt`) and ends that miss one of the further conditions in `GBR9.Red9At`. Here B is the set of points that belong to one lift of the root over
its whole box. The fifth coordinate of a point is the ratio m4/m0 of two masses, here from 1/19 on.

## What the program does

`bash make.sh MODULE OUT` writes the text of MODULE to `OUT/<path>.lean`. It reads nothing outside of this folder.

The lists make up 99 of 100 characters of such a file (half a million a root), and they follow from the certificate. `data/<TABLE>.xz` keeps the text of
every file with a mark in the place of each list, and the records of the certificates: box, start values, radii, degrees, word length. These are the
numbers that stand in the certificate modules of the library or in the files that use the root. The program computes each list anew:

1. Newton steps on Taylor polynomials with integer coefficients give the root and the inverse matrix over the box (`program/rows.py`);
2. the eleven quantities of the tests are formed from them, with a bound for every rounding (`program/packed.py`);
3. each polynomial is packed into one integer, as the Lean library does it (`program/taylor.py`).

Everything is integer arithmetic. So the bytes do not depend on the machine, the processor or the version of Python. A name with `~2` behind it in a table
is a second root or certificate of the same name; the mark never reaches the text.

## Versions and time

Python 3.9 or later, standard library only: 3 to 4 seconds a root on one processor, .1 GB of memory; a file has 1 to 15 roots, some have none of their own.
With `LONG_INTEGERS=flint` in front of the command the program takes the long integers of the library FLINT (python-flint) in place of Python's own: the
same digits in a seventh of the time.
All 73,387 files were written once more by this program and compared with the SHA-256 of the texts that were compiled: 73,387 of 73,387 equal.
Most of them with FLINT, 1,212 also with Python's own integers.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. One to thirty minutes a file, 4 to 14 GB of memory.
A file reads nothing but the modules that it imports: the library, the certificate module of its box, and for shared roots the files of that root.

## Stored heads

The head comments (`/-! .. -/`) name the program that wrote the file and the short name of its maker. They are part of the compiled file and stay as they are.
