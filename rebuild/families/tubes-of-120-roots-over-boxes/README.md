# Tubes around 120 roots, over boxes in three parameters

This folder writes 111,333 Lean files: the modules `NPAL1.PR..` (14,336 pieces, 100,965 files) and the modules `NPAL1.RR..`, `NPAL1.RTR..`
(owners, 10,368 files). They stand below `G1NPA.TOP.UAV1`, in inputs 24 to 27.

## What the files say

A *piece* is a box in three real parameters (w, q, t). Over such a box the equations of five kinds (`PNa`, `PNb`, `PNeP`, `PNeM`, `PNf`; seven
polynomial equations in seven complex unknowns each) have 12, 36, 18, 18 and 36 roots that are needed, 120 together.

| files | number | content |
|---|---|---|
| `..P<box>.R0` to `R3` | 38,184 | 30 roots each, second order records: centre, slopes, inverse matrix and its slopes, radii, as whole numbers over 2^80. The kernel checks for each that over the whole box exactly one root lies in the tube, that one of eight test numbers keeps a positive real part on the tube, that two quantities do not vanish, and that the first unknown fits the common tube `U` |
| `..P<box>.B<n>` | 30,774 | the same for 5 or 20 roots, fourth order records: the quadratic and cubic part of the root path is taken out first |
| `..P<box>.UD` | 14,336 | the common tube `U` of the piece and the box of the parameters |
| `..P<box>.Piece` | 14,336 | all 120 records together; any two of them are different roots; the theorem `piece` |
| `..P<box>.PieceW` | 3,335 | the same piece with a larger radius of `U` |
| `RR..`, `RTR..` | 10,368 | owners: every point of a leaf of the corner whose pair of unknowns passes the test of the leaf lies in one of the named pieces |

## How to call it

```
bash make.sh NPAL1.PR4N1H150.P044.R2 OUT      # all texts of the piece PR4N1H150.P044, below OUT/NPAL1/PR4N1H150/P044/
```

It needs `zstd` and Python 3 with numpy, and better a C compiler too; `PYTHON=..` names the interpreter, `LANES=..` the number of processes. A piece with second order records takes
about 70 seconds of one processor, a piece with fourth order records about 40 minutes (first form) or three hours (later forms). The texts of most of
these lie in packs too, see "Same bytes".

It reads nothing outside this folder (`INPUTS.tsv`: none).

## What is computed and what is data

* `data/pieces.tsv`: a line for each piece: its form, its box as six rational numbers, its set of start points, the least radius of its common tube.
* `data/starts.json`: 62 sets of 120 start points. Newton steps lead from a start point to the root at the centre of a box; a set serves some hundred boxes.
* `data/equations.json`: the equations and the test numbers of the five kinds as terms; `data/equations_inverted.json`: the same with two unknowns of
  the first kind inverted (form 4F).
* `data/owners.tar.zst`: the owners, as texts, 944 MB plain and 20 MB packed; `make.sh` takes the one that is asked for out of it.

Everything else is computed: roots, slopes, inverse matrices, radii, the choice of the test number, the common tube, the tests that two roots differ
(`program/tube.py` for second order, `program/record4.py` and `program/piece4.py` for fourth order), and the texts (`program/piece2.py`, `program/piece4.py`).

## Same bytes

The SHA-256 of each text made was held against the published list of the Lean texts.

* Second order: all 9,546 pieces, out of 114 grids, were made anew in full: all 60,611 files are the same, none differs. (That run took the routines of numpy itself, on
  processors with AVX-512; the steps written out here, see below, gave the same bytes in 32 of these pieces by lot.)
* Fourth order: 4,790 pieces. Eleven whole pieces of the forms 4A, 4B, 4D, 4E and 4F came out the same (124 files). For every piece the 120 roots are those of the texts, and in
  one record of every one of the 30,774 record files the slopes, the inverse matrix, its slopes and the polynomials of the root path are the same.
* With the folder exactly as it is here: one hundred pieces drawn by lot, fifty of second and fifty of fourth order, 320 + 418 files. All are the same.
* The texts of the other 4,740 pieces of fourth order (39,936 files) lie in the packs `texts-beside-the-programs`, each with its published SHA-256, so that nobody
  has to compute these pieces.
* Owners: the texts themselves. 2,486 of them (`NPAL1.RR<n>N<n>G..`) have a neutral head: a bracket with the name of an internal note was taken out of the
  comment at the top, nothing else. `data/new_sums.tsv` gives for each of them the published SHA-256 and the new one.

## The same last digits on every processor and system

For small linear systems, inverses and products of small matrices numpy takes other routines on a processor with AVX-512 than on one without, and these
round differently. The pieces were made on both kinds; the last field of a line of `data/pieces.tsv` says which: `512` = with AVX-512 (14,126 pieces),
`256` = with AVX2 only (210 pieces). `program/small_steps.c` writes out the steps of both kinds one by one; `make.sh` compiles it, and without a compiler
`program/small_steps.py` takes the same steps in plain Python, slower. The length of a complex number, which Python takes from the C library, is formed in
`program/length.py`, because the builds of that library round it differently. So every x86-64 processor with a fused multiply-add (since about 2013) gives the
published bytes. Tried under Debian 13 (glibc 2.41, Python 3.13.5, numpy 2.5.3) on an Intel processor, once as it is and once with everything above AVX2
switched off in numpy and in its linear algebra library: 32 pieces of second order by lot (198 files) and one piece of each of the five forms of fourth order
(4A, 4B, 4D, 4E, 4F; 58 files). Both times every file had its published SHA-256.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, one file at a time with `-j1 -DElab.async=false`. The files read nothing but the imported modules.
