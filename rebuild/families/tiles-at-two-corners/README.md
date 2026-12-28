# Tiles at two corners of a cell

In Case 1 of one cell the admissible points have two real coordinates x and y (or x and t = 1/y), and the plane of these coordinates is covered by tiles. Three of these tiles lie at the two corners (x, y) = (-1, 1) and (-1, -1), where x^2 = y^2, and have a certificate of their own. Each is cut into boxes. For a box a search tree shows that every solution of the equations over it is real. An admissible point is never real, so none has its coordinates in the box. The program finds this tree and writes it as Lean text; the kernel checks it. There are 3,315 files: 148 boxes at the one corner (`NPGC1RB_...`), 299 boxes with an orientation at the other (`NPGC1RD_...`) and five files that put them together (`NPGC1RT_...`).

    bash make.sh NPGC1RD_q_000003_F OUT

writes one file, and with it the other files of its box, because they are made together. `bash make_many.sh NAMES OUT` writes all modules named in the file NAMES, one a line. The program reads nothing outside this folder.

## Kinds of files

* `<box>_B`: numbers only, approximate inverses of the denominators for the box and its part boxes.
* `<box>_P<k>`: parts of the search tree. The kernel decides that the test of each part says yes: no solution has its number s in the squares of this part, or every solution with small s is real.
* `<box>_F`: the parts put together. For `NPGC1RB_` this is `box`, the statement `BoxCovered1`: at every point of Case 1 over the box the linear system `J7Inj` has only the zero solution. It holds because there is no such point. For `NPGC1RD_` it is `side`: for one orientation every solution over the box with |s| at most 1 is real (`SideOKR`).
* `NPGC1RT_...`: the boxes put together, `BoxCovered1` for a whole tile or for a strip of one.

The name of a box is its path. For `NPGC1RD_` the digits 0 to 3 halve the square [0,1] x [0,1] again and again, and the letter o or q before them is the orientation. For `NPGC1RB_` the word before the path names the square from which the halving starts; these squares are listed in the programs (`ROOTS`).

## Where the texts come from

`data/boxes.tsv` names the 447 boxes, with the number of blocks of each. Everything else is computed: the search works in exact integer arithmetic with intervals (64 binary places) and always gives the same tree.

## The same bytes

Python 3.14.4 with mpmath 1.3.0. No other package, no matrix library, no setting of the processor matters.

All 3,315 files were written again with this folder on Debian 13 (x86-64). Each of them has the checksum of the list.

## Time

One second to 9 minutes a box on one busy processor, half of the boxes in less than 14 seconds. If `python3` has no mpmath, name another one: `PYTHON=/path/to/python bash make.sh ...`.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files were compiled with `-j1`.
