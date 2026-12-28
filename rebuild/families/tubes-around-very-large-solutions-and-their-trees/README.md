# Tubes around very large solutions, their exclusion and their trees

A program with its tables. It writes the 8,702 Lean files of the package `MWBT013` that belong to its 149 parts, byte for byte; `MAP.tsv` has one line for each kind, and every name
fits exactly one line. They stand below the theorem `D3ASM1.LastThmR23` (input 33). Seven more files of the package, its small library, are among the library texts.

## What the files say

The masses are 1, m1, m2, m3. Ten polynomial equations (`NKTube.SF.rowsA`, a file of the library) have ten complex unknowns: d0, d1, d2, d3, one for each mass, and R01, R02, R03, R12, R13,
R23, one for each pair. Three solutions (called Z1367, Z1369 and Z1375 in the names) are followed over a region in which m3 is by far the largest mass (m2/m3 is at most 2/25, m1 between 1.09
and 4.17, m3 at least 243) and in which they grow without bound towards one edge. The region is cut into 149 parts, each with its own coordinates: a mass is a constant times whole powers of x1, x2, x3; a part is a box
in these coordinates, cut into smaller ones by halving, and x3 may begin at 0, where m1/m2 is 0.

| names | number | content |
|---|---|---|
| `<part>.C<n>` | 4,061 | up to 24 certificates, one for each small box: a polynomial of degree 6 in the box coordinates for each of the ten unknowns (`uPolys`), scaled by a constant and whole powers of x (`ucR`, `ucI`, `E`), an approximate inverse of the matrix of derivatives (`ys`), radii (`rd`) and bounds (`ell`). The kernel computes the test `checkNK2` on each and it answers yes (`cert_ok`). By `NKDSharp.V2.checkNK2_sound` the tube around the polynomials then holds exactly one solution over every mass of the box |
| `<part>.K<n>`, `D<n>` | 2,119 | `Kill6` for these tubes: no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its chart point in the tube or in one of its copies turned by a third of a circle or mirrored |
| `<part>.B<n>` | 58 | a few enlarged tubes over tiny boxes that join two neighbours |
| `<part>.P<n>`, `T0000` | 1,969 | the tree of the boxes: neighbours hold the same solution at every wall; in `T0000`: over every mass of the part exactly one solution lies in the tubes, and `Kill6` holds for them (`PieceG`) |
| `<part>.Reg`, `Ch0000`, `Fr0000` | 447 | the region of the masses, its coordinates, its root box |
| `Join.<name>` | 48 | the parts of one solution put together to one piece |

## What the program computes

There are 95,776 certificates with some 2,000 whole numbers each, 5.3 of the 5.4 GB of all texts. All but twenty of these numbers follow from the box and from the solution at its centre. They were
computed in double arithmetic by a search program, and `program/numbers.c` takes the same steps again: it follows the solution by small Newton steps from one given point to the centre
of the part, along the tree of the boxes to the box, and from there to 343 points of the box; the polynomials are least squares fits. So the tables hold only

* `data/parts.tsv`, one line a part: its name, the kind of steps (13 or 5: which of the search program's settings were on), nine powers and three constants of the coordinates with the root
  box (in units of 2^-64), the start (three numbers for the masses, then the solution there) and the tree of the boxes. The tree is a word: the boxes in the order in which they are taken from a
  stack, the second half first; `0`, `1`, `2` for a box that is halved in x1, x2 or x3, `c` for a box with a certificate, `.` for one outside the region. `A`, `B`, `C` stand for `0`, `1`, `2` where the
  search did not reach the centre of a box and halved it at once, so that its halves got the next numbers before their turn;
* `data/radii/<part>.xz`: for every certificate, in the order of the numbers of the boxes, its ten radii and ten bounds;
* `data/texts/<part>.xz`: all other files as they are, `data/sums.tsv.xz`: SHA-256 of every text.

That is 21 MB in place of 2 GB (5.4 GB unpacked). The boxes and the starts were found by a search that is not part of this folder. Nothing depends on it: Lean checks every certificate, and the trees say that no box is missing.

## Use

    bash make.sh MWBT013.Z1369_s0c0.C0000 OUT          one file, to OUT/<its path>.lean
    bash make.sh @LIST OUT LANES                       every module of the file LIST, one name a line
    bash make_many.sh NAMES OUT 60               the same for the file NAMES
    bash make.sh all OUT LANES                         all of them

`python3` (3.8 or newer, no other library) and a C compiler have to be there (`CC` names one). The C program is compiled once into `OUT/.program`. A file with certificates takes a second or two, all files take three and a half hours of one processor. Every text is held against
`data/sums.tsv.xz` before it is written; if one differs, the program says its name and ends with 1.

## Tested

Every one of the 8,702 texts was written by this folder in a bare Debian 13 (gcc 14.2, python 3.13.5, GNU C library 2.41, no network, nothing else of ours) and has the SHA-256 of the list of the
Lean sources.

## Same bytes on another machine

The numbers are plain double operations in a fixed order; the quotient of complex numbers is written out in `program/numbers.c`. The length and the logarithm of a complex number end on other last
digits in other editions of the C library; `program/glibc_steps.c` holds their steps as the GNU C Library 2.43 takes them. That file alone is under the LGPL, version 2.1 or later; its head says where
the steps come from and what was changed. From the C library come `pow`, `exp`, `log`, `log1p`, `atan2`, `sin`, `cos` and `log2`; those of the GNU C library 2.41 and 2.43 give the same digits on a processor
with fused operations (since about 2013). With another library or on an older processor last digits may differ, and then the program says so.

## Heads

The comment at the head of a file names the programs that printed it; these short names have no other meaning. They stay because Lean keeps such a comment inside the compiled file.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The 149 files `T0000` make Lean warn about a name that stands twice in the path of a declaration, and Lean stores the warning
together with the place of the text on the disk: compiled in another folder such a file has the same definitions, statements and proofs, but not the published SHA-256 (`warning stored` in the map).
