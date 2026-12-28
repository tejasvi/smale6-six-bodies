# Kill modules of slanted and bent boxes

One file `P55QS.<group>.K<n>` (or `P55QR.<group>.K<n>`) holds up to ten boxes in three real parameters, the positions n, n+1, .. of its group, each with a certified solution of the eight equations. For a box it states
`TreeBd r<n>_T r<n>_d kind r<n>_ls r<n>_c`: there is a list of boxes, the leaves of the tree of cuts `r<n>_c` of the whole cube, and on each of them the kernel test `lxF` answers yes for both lifts of the solution. A lift
passes by the sign of a mass, by six thresholds, or by thresholds and windows for the labels (the leaf in `r<n>_ls` says which). `P55S.KillV1` (library) proves what follows: no gauge end with the core's
own signs lies over either lift of any solution of the record, at the points of the box where the parameter p is not 0. The files are used by the packages `P55XV..`.

## What the program does

`program/kills.cpp` writes the text of a module from a short table, byte for byte as ours.

1. For each box the table gives six decimal numbers, the kind of the piece of the curve, the direction (nine whole numbers) and, where the box before is not near enough, a rough zero. The program finds the zero of the
   eight equations at the centre of the box (`tubes.h`, 33 or 66 digits), then the zero as a polynomial of degree 6 over the box and sixteen radii (`taylor.h`). After the search of the zero everything is
   whole-number arithmetic over 2^64, so the result does not depend on the machine. These are the tubes of the packages `P55N..`; the three headers are the ones of the folder `tubes-out-of-boxes-and-rough-zeros`.
2. The numbers of the leaves (thresholds, windows, lower bounds) stand in the table as they stand in the text, in a shorter notation. They were found by a search; here they are data.
3. Everything else in the text follows from the tree of cuts.

Two small things that differ between groups stand in the tables: the factor of the radii (9/8 or 33/32), and in ten early groups the centre polynomials with all their digits (word `whole` in the first line).

## How to call it

    bash make.sh P55QS.LSB19k.K4 OUT        one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

Needed: g++ with libquadmath, xz. The program is compiled into OUT/.kills at the first call.
`kills -check TABLE SUMS 0 1` (TABLE = an unpacked table, SUMS = lines `module TAB sha256`) writes the texts of a table in memory and compares their sums.
`kills -sums TABLE 0 1` writes them in memory and prints `module TAB SHA-256` of every written text.

One box takes about 40 ms, a module of ten boxes .4 s; all 344,321 modules (3,439,741 boxes) some 45 processor hours.

## Data

`data/<package>.<group>.xz`, one table for each of the 584 groups; the head of `kills.cpp` describes the lines. There is no other input (`INPUTS.tsv`: none). Lean reads no file and starts no program while it compiles such a module.

## What was checked

Every one of the 344,321 texts was written by this program from these tables (`kills -sums`), and its SHA-256 is the one of the published list.
The stored comment at the head of a file names the program that wrote it first.
