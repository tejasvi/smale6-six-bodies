# Tubes closed by masses, sizes and phase

29,562 files of two packages (`MAP.tsv`), both used in input 3. A *tube* is an enclosure of one solution of eight equations over a small box of three real parameters, the real and the imaginary part of a number p and one more.
The solutions here lie near one curve, the *pole curve*. A tube consists of the box, of eight complex polynomials of degree 6 (the centre of the enclosure) and of a radius for each unknown. A file holds the records of some
tubes, for each one a tree that cuts its box into smaller ones, and the theorem that the kernel's test of the record with this tree says yes. At each leaf of the tree a test excludes both lifts of the solution: by the signs of
the masses, by sizes and a phase, or by sizes alone. What a passed test means is proved once in the library (`APH.chkP_sound`, `R3SL.tubeKillBdK_of_P`, `R3SL.tubeKillBdKW_of_P`).

* `APHK.<list>.B<n>`, 7,841 files, 92,954 tubes: the boxes stand upright.
* `R3KP.<set>.<name>K<n>`, 21,721 files, 74,446 tubes: the boxes are slanted or bent along the curve; `d<n>` is the direction. Where a part of the box lies outside the masses that are allowed, a window stands in front (`w<n>`).

## How to write a file

    bash make.sh R3KP.LWB546.SP1K162 OUT        one module
    bash make_many.sh NAMES OUT                 all modules named in the file NAMES (one a line), on all processors

Needed: g++ with libquadmath, xz. No BLAS, no Python, no network, no particular processor. The program is compiled into OUT/.phase at the first call. Several calls may write into the same OUT at the same time. A tube takes about
20 milliseconds, all files together about one processor hour.

## What the program does

`program/phase.cpp` writes the text of a module from a short table, byte for byte as in the list of the Lean sources.

1. The table gives the box, the kind of the piece of the curve, the direction and, where the zero of the tube before is not near enough, a rough zero with three digits (53,448 of the 167,400 tubes). The program finds the zero
   of the eight equations at the centre of the box (`tubes.h`, 33 or 66 digits), then the zero as a polynomial of degree 6 over the box and the radii (`taylor.h`); of the radii for the real and the imaginary part the larger one
   stands in the text. After the search of the zero everything is whole-number arithmetic over 2^64, so the result does not depend on the machine. The three headers are the ones of the folders
   `tubes-out-of-boxes-and-rough-zeros` and `kills-of-slanted-and-bent-boxes`.
2. The tree with the numbers at its leaves stands in the table as it stands in the text, in a shorter notation. It was found by a search; here it is data.
3. The frame of a file has one form for each edition of the program that wrote the texts first (`program/forms.txt`).

`phase -sums program/forms.txt TABLE 0 1` (TABLE = an unpacked table) writes all texts of a table in memory and prints `module TAB SHA-256`.

## Data

`data/<beginning of the names>.xz`, one table for each of the 220 groups, 3.1 MB together; the head of `phase.cpp` describes the lines. There is no other input (`INPUTS.tsv`: none). Lean reads no file and starts no program while
it compiles such a module.

## What was checked

Every one of the 29,562 texts was written by the program of this folder (`phase -sums`), and its SHA-256 is the one of the list of the Lean sources.

The stored comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning.
