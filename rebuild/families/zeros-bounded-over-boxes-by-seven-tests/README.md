# Zeros bounded over boxes, by seven tests

This folder writes 21,962 Lean files: all modules whose names begin with `H2PB`, but one (`H2PBTNT_c9780`, which stands as a text in another folder). They are used in input 35, below the theorem of the module `H2bP2FinalV1`.

## What the files say

The equations of a central configuration of four bodies with two parameters (x2, x3) are seven polynomial equations for seven complex unknowns. The proof needs that over a box of parameters no zero of them runs away to infinity. Each theorem `hR_<box>` of these files says just that: there is one number R such that every zero of the seven equations, for every (x2, x3) in the box, has norm at most R. (In Lean: `H2CellHRMix.HROut (QBox a b c d) U`, for every set U of zeros that one does not want to count.)

There are seven ways in which unknowns could run to infinity while the equations still balance. Each leads to limit equations, and these have no solution if a certain expression in x2 and x3 is not zero. So a box is done when seven expressions stay away from zero over it. For each of the seven a file holds a tree of small boxes, and for each small box the parts of the expression (inverses, square roots, cube roots, for the seventh test also the roots of a polynomial of degree 5) as polynomials of order 2 or 3 in the two variables with a proved error. The kernel computes that these numbers are right and that the expression is not zero (`checkPB7`).

| file | number | content |
|---|---|---|
| `<group>_<n>` | 1,439 | up to 20 boxes, each with its seven trees and its theorem |
| `<group>S_<n>` | 17,512 | the trees for pieces of boxes that had to be cut first; one file has about 400,000 bytes |
| `<group>W_<n>` | 3,011 | one such box: its pieces put together, and its theorem |

## How to call it

```
bash make.sh H2PBWr4e00_000 OUT             # one file
bash make.sh H2PBWr4es00S_001 OUT           # one file; the whole box to which it belongs is computed
bash make.sh --group H2PBWr4es00 OUT        # all files S and W of one group
```

It needs Python 3.13 or later and nothing else: no further package, no compiler, and it reads nothing outside this folder. An older Python 3 gives the same text, but slower, because the operation `math.fma` is new in Python 3.13 and is replaced by exact fractions there. A file takes about a tenth of a second when a group is written; a single file `S` takes as long as its box, for the largest box (668 files) some minutes. All files together have about 7.3 GB.

## The data

`data/boxes.tsv` is a list of boxes, 1.7 MB: for each its name, its four sides, how it is cut and into which files it goes. There are no certificates in it, because all numbers in the files are a function of the box; `program/cones.py` computes them. No search is needed.

## Same bytes

All 21,962 files were written with this program from this list of boxes, with Python 3.13 on a processor of the AMD Zen 4 family, and all have the SHA-256 of the published list.

The numbers are found in double precision and then proved with whole numbers. When the files were first written, three steps came from libraries whose last digits depend on their version or on the processor: the length and the square root of a complex number (C library), the roots of a polynomial of degree 5 (`numpy.roots`, that is LAPACK), and a constant matrix (`numpy.linalg.pinv`). `program/quintic.py`, `program/from_glibc.py`, `program/from_python.py` and `program/cones.py` write out every operation of them, and the matrix stands in the program. So the text does not depend on numpy, on the version of the C library or on the kind of x86-64 processor.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`: the files `S` of a box before its file `W`. While Lean compiles such a file it reads only the files that it imports and starts no other program. In our records most files took less than 16 GB of memory; two files with 20 boxes (2.5 to 2.8 MB) took more than that and about 20 minutes.

## Steps taken from other programs

`program/from_glibc.py` follows two functions of the GNU C Library and stands under its licence (LGPL-2.1-or-later); `program/from_python.py` follows a function of Python (PSF-2.0); `program/quintic.py` follows the order of operations of LAPACK (modified BSD licence). The heads of these files say what was taken and what was changed.

## Names inside the texts

The head comment of each file names the programs that first wrote it. It has no other meaning. It stays because Lean keeps such a comment inside the compiled file.
