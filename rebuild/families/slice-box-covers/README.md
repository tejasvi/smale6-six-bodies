# Slice covers: trees of halvings coded as numbers

11,117 Lean files `GbPk_*`, `GbPkL_*`, `GbPkQ_*`, `GbPkB_*`, `GbPkRM_*`, all below the theorem of the module `CaseIpB2SliceFinalTop_v14`. The program writes them again.

## What a file says

Four real coordinates run over a box, given by eight integers in units of 2^-40: two real parameters of the chart, and the real and the imaginary part of a complex number, P or (in the files whose theorem is called `BoxClosedQ..`) Q. For each box of the file there is a theorem `BoxClosed..`: there is a tree of halvings of this box for which the test answers yes. The library proves what this means, with one theorem for each chart. `boxClosed_CplxPos_sound` and its sisters: the equations of the chart have no solution over this box with |P| <= 17/16 and |Q| > 5/16. `boxClosedQ_CplxPos_sound` and its sisters: none with |Q| <= 5/16 (and Q not 0, in every chart but `CplxPos`). The box is halved in one coordinate after the other. What remains are leaves with a certificate: a reason (outside a disc, an interval that misses zero, a factorisation) and, where a root has to be followed, an approximate root as two integers with its scaled inverse. The tree is cut into pieces of at most 40 or 80 leaves. A piece is one hexadecimal number; the kernel decodes it, walks the tree and computes that every leaf holds. The rest of the file glues the pieces together.

The chart stands in the name (`CplxPos`, `RPosHi`, `RNegInf`, `RNegMid`, `RNegHi`, `RPosLo`). The letters behind `GbPk`: none = first pass, `Q` = the boxes in Q instead of P, `L` = later boxes, `B` = the band between two regions, `RM` = the chart `RNegMid` with a larger set of reasons. Behind `GbPkL_`, `GbPkB_` and `GbPkRM_` the set of reasons (`P`, `Q` or `P11`) stands before the chart.

## How the program works

`make.sh MODULE OUT` finds in `data/modules.tsv` which boxes the file holds: a chart letter code and a path, two digits base 8 for every halving (coordinate and side). `data/settings.tsv` says for every start box how the search was set (how the coordinate for the next halving is chosen, the greatest depth). Then the program

1. builds the tree of each box anew: interval arithmetic with integers for the test, floating point for the approximate roots and for the choice of the next coordinate;
2. cuts it into pieces, codes each piece as a number, joins neighbours where the file has pieces of up to 80 leaves;
3. writes the file.

Only + - * /, square roots, a power with exponent 1/3, an angle and its cosine and sine of the machine's numbers are used. The length of a complex number, whose last digit differs from one edition of the C library to the next, is computed in fixed steps, so the files come out the same on every system whose processor has fused operations (built since about 2013); on an older one a few files could have another number.

## Folder

* `program/make_file.py` writes one file; `program/gen/` holds the search for the three sets of reasons (`P`, `Q`, `P11`), the coding and the writers.
* `data/modules.tsv`: file, way of packing, leaves a piece, form of the pieces, set of reasons, chart, prefix of the theorem names, boxes.
* `data/new_sums.tsv`: for every file the SHA-256 of the text that was compiled for the proof, and that of the text as this program writes it.
* `data/settings.tsv`: set of reasons, start box, choice of the coordinate, greatest depth, leaves a piece of the first cut. Most start boxes may be halved 30 times more. Four rows have a depth of 1, 2, 2 and 5: these boxes lie so deep that the first search, which had begun further up, had only so many halvings left there, and took another way than with 30.

`make_many.sh NAMES OUT [LANES]` writes all files named in NAMES, several at the same time. If gmpy2 is installed the program uses its numbers: the same files in a third of the time.

## Foreign code

`program/gen/gbk/length_after_glibc.py` is written after a file of the GNU C Library (LGPL-2.1-or-later); it says which one and what was changed.

## Versions and time

Python 3.13 or 3.14, no other library. About 15 leaves a second on one processor: a file of 1,300 leaves takes a minute, a file of 28,000 leaves half an hour. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## Neutral head

The first comment of every file names the way of packing and the boxes; it stands in no compiled file. When the files were compiled for the proof, one more word stood in its first line; so a file as the program writes it has another SHA-256: `data/new_sums.tsv` gives both. With `SLICE_WORD` set to that word (and a blank) the program writes the older line.

## What does not repeat to the byte

Nothing known.

## What Lean reads while it compiles such a file

Nothing but the imported modules, which stand in the library. The program itself needs nothing from other folders (`INPUTS.tsv`: none).

## Tried

When this page was closed, 5,496 of the 11,117 files had been written again by this program, under the Python 3.13.5 of a plain Debian 13, and compared with the sums in `data/new_sums.tsv`: every one is the same. Most of them were drawn by lot, the others are files whose search comes near its greatest depth; every kind of file is among them (first part of the name, chart, set of reasons), of the six smallest kinds all 44 files. The texts of the files that were not compared lie in the packs `texts-beside-the-programs` (only their first comment is another one), so nobody has to compute them.
