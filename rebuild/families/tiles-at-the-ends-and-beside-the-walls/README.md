# Tiles at the ends of curves and beside the walls

A program with its tables: it writes 11,234 Lean files, each byte for byte as it was compiled:

| names | files | chart (first word of the test) | unknowns |
|---|---|---|---|
| `EndT0<..>` | 3,641 | `T0`: three bodies close together, one far away; the mass of one of the three is the unit | 9 |
| `EndT0s<..>` | 4,754 | `T0s`: three close together, one far away; the mass of the far one is the unit | 12 |
| `EndTQ123T0BLocTipV<n>` | 128 | `Q123T0B`: `T0` in rescaled unknowns, near a tip | 9 |
| `FarT0r1.<..>`, `FarT0rG1.<..>` | 605 and 18 | `T0` over small boxes of the masses | 9 |
| `FarWall1V5.P<zone>L<n>` and `..E<n>` | 1,044 and 1,044 | `FarCornQ1LV5`: beside a wall | 9 |

    bash make.sh EndT0PmW3S013V3000 OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

(52 more files of the first two kinds stand in the common library.)

## What a file says

The solutions of a system of equations for central configurations of four bodies depend on the masses. A chart describes a part of them by nine or twelve complex unknowns z, as many equations, and three parameters: two real ones t1, t2 and a third, p, that may be complex. A *leaf* is a small box: two intervals for t1 and t2 and a disc for p.

A file holds up to nine leaves, mostly six. For each it has

* `zN<k>`: one long number, in which the zero of the equations over the box is packed as polynomials of degree 6 in the three parameters (coefficients in units of 2^-32),
* `yN<k>`: another one, with an approximate inverse of the matrix of derivatives as polynomials of degree 1 (units of 2^-14),
* `leaf<k>_ok`: the kernel computes the test `checkLeaf` on these numbers and two lists of radii, and it answers yes: over the whole box there is exactly one zero within the first radii of the polynomials, and it lies within the second radii. Where the chart ends in the disc (all but `FarWall1V5`), the test also says that on the circle of 15/16 of the radius the last unknown differs from its value in the middle of the disc by more than a given amount.

The files `FarWall1V5.P<zone>E<n>` draw the conclusion for the leaves of `..L<n>`: `D<k>_tubeFacts` says that the tube around the zero, over a closed set of masses in the box, is closed, lies over the set, holds all points near each of its zeros, and has only finitely many zeros over each point (`GBC127A1.TP.TubeFacts`).

## What the program does

* `program/tiles.c` computes the two long numbers of a leaf from its box and a zero near the middle: Newton's method at 49 x 81 points of the box, then the polynomials that fit best (at these points they are plain sums), then rounding to whole numbers. In double precision; nothing in it has to be trusted, Lean checks every leaf in whole numbers. (The same program as in the folder `tiles-in-seventeen-corner-charts`, with room for twelve unknowns.)
* `program/write_text.py` finds the entry of a file and puts the numbers into its text.
* `data/entries/`: for each file its text with a mark in place of every long number, and for each leaf a zero near the middle of the box (five digits). The boxes and radii stand in the texts. `data/charts.json`: the equations of the four charts and their derivatives as straight-line programs.

The boxes were found by a search, and the radii by the exact test itself in whole numbers; these programs are not in this folder.

There are 64,811 leaves. In 23 of them one coefficient lies so near to the middle between two whole numbers that our file has the neighbour of the number that the program finds; these places are marked in the table.

It needs Python (tried with 3.13 and 3.14), a C compiler (`cc`, or `CC=..`; tried with gcc 15.2) at the first call and the command `zstd`; no packages. All operations are written out and compiled without contraction, so every processor gives the same bytes.

## Checked

All 11,234 texts were written by this folder as it stands (`--all`, Python 3.13.5 on Debian 13, AMD processor, the C program compiled with gcc 15.2) and compared with the list of the files that were compiled: 11,234 equal, none different. A draw of 60 files was written on an Intel processor as well: 60 equal.

## Time

A file takes one to three seconds on one processor, a file without numbers a tenth of a second; all files together less than two processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
