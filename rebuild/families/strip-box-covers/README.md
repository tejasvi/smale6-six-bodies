# Strip covers: trees of halvings coded as numbers

9,503 Lean files `GbPiSSg_*`, all below the theorem of the module `CaseIpB2SliceFinalTop_v14`. The program writes every one of them again.

## What a file says

Four real coordinates run over a box, given by eight integers in units of 2^-40: two real parameters of the chart, and the real and the imaginary part of a complex number Pi. For each box of the file (a "group") there is a theorem `BoxClosed_..`: there is a tree of halvings of this box for which the test answers yes. The library proves what this means (`boxClosed_PiBCplxS0_sound` and its sisters, one for each chart): the equations of the chart have no solution over this box with |Pi| <= 1034834473201 / 2^40, which is 16/17 rounded up. The box is halved in one coordinate after the other. What remains are leaves with a certificate: outside this circle, or a reason for each of the three cube roots of one quantity (one of three quantities is not zero; three products cannot be equal in size; a linear combination of two equations is never zero; a ratio is not a positive number). A piece is a part of the tree with at most 40 leaves, written as one number; `by decide +kernel` lets Lean's kernel decode it and compute the test of every leaf. The last lines join the pieces.

The second part of the name is the chart: `PiBCplxS0` with `q0` to `q6` (seven parts of the first coordinate), `PiBRnhiS0`, `PiBRnhiS1`, `PiBRploS0`, `PiBRmidS0`, `PiBRhiIu0`, `PiBRninfIu0`. What the charts are stands in the Lean library: `CaseIpB2SlicePiSPath_*`, the files that these files import.

## How the program works

`make.sh MODULE OUT` finds in `data/files.tsv` which groups the file holds: a path of digits, for every halving `2 * coordinate + side`. Then it

1. builds the tree of each group anew: the operations of the chart (`data/programs/*.json`) are evaluated with Taylor forms of degree two whose coefficients and errors are whole numbers; approximate roots and the choice of the next coordinate use the machine's numbers;
2. cuts the tree into pieces of at most 40 leaves and codes each piece as one number;
3. writes the file.

Behind the path of a group stands where the search had started when the file was first made: nothing (at the group itself), `:k` (k halvings above it) or `+a,b,..` (at the parts a, b, .. of the group). It matters for the order of the halvings. `!` behind a start: where Q^3 is small, the search may take one reason for all three cube roots at once (chart `PiBRploS0` only).

Only + - * /, square roots, a power with exponent 1/3, an angle and its cosine and sine are used. The length of a complex number, whose last digit differs from one edition of the C library to the next, is computed in fixed steps, so the files come out the same on every system whose processor has fused operations (built since about 2013); on an older one a few files could have another number.

## Folder

* `program/make_file.py` writes one file; `program/strip_search.py` holds the search and the coding; `program/tm2p_exact_lib_v1.py` the arithmetic, the same as the Lean definitions of the test.
* `data/files.tsv`: file, form of the head, chart, groups.
* `data/new_sums.tsv`: for every file the SHA-256 of the text that was compiled for the proof, and that of the text as this program writes it.
* `data/programs/`: for each chart the operations in the order of their evaluation: operation, arguments (numbers of earlier lines), factor, rounded or not; and which of them are the quantities named above.

`make_many.sh NAMES OUT [LANES]` writes all files named in NAMES, several at the same time. If gmpy2 is installed the program uses its numbers: the same files in a third of the time.

## Foreign code

`program/length_after_glibc.py` is written after a file of the GNU C Library (LGPL-2.1-or-later); it says which one and what was changed.

## Versions and time

Python 3.13 or 3.14, no other library. About 10 leaves a second on one processor. A third of the files take a few seconds, most of the others (1,000 to 2,700 leaves) two to ten minutes on a busy machine, with gmpy2 one to four; the whole folder takes about 550 processor hours, with gmpy2 about 200. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## Neutral head

The first comment of every file names the way of packing and the chart; it stands in no compiled file. When the files were compiled for the proof, one more word stood in its first line; so a file as the program writes it has another SHA-256: `data/new_sums.tsv` gives both. With `STRIP_WORD` set to that word (and a blank) the program writes the older line.

## What does not repeat to the byte

Nothing known.

## What Lean reads while it compiles such a file

Nothing but the imported modules, which stand in the library. The program itself needs nothing from other folders (`INPUTS.tsv`: none).

## Tried

All 9,503 files were written again with this program under the Python 3.13.5 of a plain Debian 13 with gmpy2 2.3.2, on AMD processors of two generations, and every one has the sum of `data/new_sums.tsv`; 130 of them, ten drawn by lot from each of the 13 kinds, also without gmpy2.
