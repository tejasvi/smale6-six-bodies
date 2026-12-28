# Closed lifts of stored certificates, on finer certificates of the parts: the rest

13,988 files, all used in input 3 (`MAP.tsv`). 2,931 of them are of the two families `SMKF..` and `SMKS..`, of which the folders `closed-lifts-from-certificates-1` to `-4` write the others; 11,057 are older forms of the
same statement (`P1CV..`, `P1SZ..`, `PHZ..`).

Each stored certificate describes a solution of six equations in six complex unknowns over a small box of three positive parameters: over every point of the box there is one inside a tube around a stated centre. It has
two lifts, A and B; in lift B three coordinates have the opposite sign. A file says for one or several such lifts that they are closed over the box, over a part of it, on its face s = 1 or where zeta = 1: every end of a
curve of solutions whose point belongs to this lift has the property `Red9At`, apart from three kinds of ends that other files treat (`RG.RestBoxKillAll`). Long lifts are cut into parts (`..P01`, `..K02`, `..C1`) with
common numbers (`..B`, `..C`, `..D`) and a file that joins them. In 217 files (`names/pieces-of-lifts.txt`) the theorem `kill` speaks of single parts of the box only; the join of the
parts stands in another file.

The proof is a tree of boxes. On each box a kernel test closes it; where the stored certificate is too coarse, the text holds a finer certificate of the solution over a smaller box.

## How to write a file

    bash make.sh PHZL01.L003K05 OUT         one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

The tar file of `DATA.tsv` belongs into this folder (the blocks of the samples lie in `data/` already); a call takes the blocks that it needs out of it. For many modules it is faster to unpack it once:
`tar -xf blocks_cl_1.tar`. Needed: g++ with libquadmath, xz and tar. No BLAS, no Python, no network, no particular processor. The program is compiled into OUT/.expand at the first call.
Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is another, the scripts end with a fault. A list takes some 20 milliseconds, all files together less than one processor
hour. Several calls may write into the same OUT at the same time.

## What the program does

`program/expand.cpp` writes the text of a module, byte for byte as in the list of the Lean sources, out of a block in `data/`. A block holds texts in which the long lists of the finer certificates were taken out; the program
puts the lists back. It is the program of the folders `lifts-closed-by-the-block-phase`, `lifts-closed-by-the-block-phase-first-form` and `lift-kills-of-the-older-waves`.

Such a list (`.._nw`) gives the solution of the six equations over a box as polynomials of degree 8 and the inverse of the Jacobian as polynomials of degree 4, all coefficients packed into a few very long numbers, some
30,000 to 45,000 characters a list. It follows from the box, which stands in the text:

1. the zero of the equations at the centre of the box, rounded to the nearest double (`lists6.h`, `tubes.h`; found with 66 digits from a rough zero);
2. the inverse of the Jacobian there, rounded to 20 binary digits;
3. Newton steps on polynomials whose coefficients are whole numbers over 2^64 (`taylor.h`, `lists6.h`), the same steps as the function `newton` of the library;
4. the widths of the digits, and the low bits of the inverse that are left out, by the radii (`lists.h`).

`program/equations.txt` has the equations as lists of instructions, as in the library (`MixHoTM.RowsFM1`; the second system there, `MixHoTM.RowsHM1`, is not used here).

What the box does not give stands in the block as data:

* The inverse was first taken with LAPACK in double. Where an entry is zero in truth, LAPACK leaves a small number, and the last digits of the polynomials depend on it. A list has ten to sixteen such places, nearly always
  ten. The numbers are whole numbers of units 2^-64.
* a rough zero, where the zero of the list before is not near enough to start from;
* in 30,394 lists, one to six places of the zero or of the inverse that were rounded the other way;
* in 3,797 lists (1,321 of them among the 30,394), for which the first zero is not known so exactly, the differences between the digits of the text and the computed ones, mostly small numbers.

The other 46,336 of the 79,206 lists need nothing more than the box, those small numbers and at times a rough zero. The lists stand in 5,287 of the files. In many others the kernel computes such lists itself (`newton ..`);
there is nothing to take out there. 3,663 lists of another kind (`cen_X..`, polynomials of degree 8 without the inverse, in the files of long lifts) stand in the blocks as they stand in the texts; their boxes are in other
files.

The trees and the numbers of the leaves were found by a search. They are data and stand in the blocks as they stand in the texts.

## Data

* `data/index.tsv.xz`, 13,988 lines: module, block, SHA-256 of the text.
* `blocks_cl_1.tar` (`DATA.tsv`, 807 MB): the 163 blocks `data/cl0001.xz` to `data/cl0163.xz`. Their form is described at the head of `program/expand.cpp`.
* `data/new_sums.tsv`: the two files with a changed head.
* `names/`: the names of the first five lines of `MAP.tsv`.
* `samples/`: four texts, as make.sh writes them.

## How it was checked

After the blocks had been packed, the program wrote every text of every block once more (`expand -sums program/equations.txt BLOCK`, BLOCK = an unpacked block). Each of the 13,988 texts has the SHA-256 of the list of the
Lean sources, but for the two with a changed head (see below).

## What Lean reads while it compiles such a file

Only its imports.

## Heads

The comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

In two files, `SMKS38534.G001` and `SMKS38535.G001`, the comment at the head named the place of a program on our machines; the words in brackets behind the name of the module were taken out. Nothing else in them was
changed, the number of lines is the same. `data/new_sums.tsv` has their names, the SHA-256 of the published text and the SHA-256 of the text that this program writes.
