# Tests of tubes on the pole curve

110,381 files of three packages (`MAP.tsv`), all used in input 3. A *tube* is an enclosure of one solution of eight equations over a small box of three real parameters, the real and the imaginary part of a number p and one
more. The solutions here lie near one curve, which the heads call the *pole curve*. A tube consists of the box, of eight complex polynomials (the centre of the enclosure) and of sixteen radii. The kernel shows that the tube
is *dead*: over no solution in it with positive real mass ratios is there an end with the signs of the core, at any point of its box with 0 < |p| < 1 and a positive third parameter, for any outer mass (`Q12R.TubeKill`). For
this the box is cut by a tree of halvings, and on every leaf of the tree one kernel test excludes both lifts of the solution: by the sign of a mass, or by six thresholds, windows and lower bounds.

* `P55Qp.<group>.K<n>`, 103,424 files: tubes whose test was cut into parts, one part a file. 1,843,419 leaves in all, at most 470 in one file. The forms of the last theorem (`r<n>_tb`, `r<n>_tn`, `r<n>_th`) go with the
  forms of the leaves. The packages `P55X`, `P55Y` put the parts together.
* `P55Qd.<group>.K<n>`, 2,749 files: parts next to p = 0. One test bounds the distance to the limit point from below.
* `P55K.S<n>.K<n>`, 4,208 files with 16,828 whole tubes, each with the start of the Newton steps written out (`r<n>_x0`, `r<n>_y0`).

## How to write a file

    bash make.sh P55Qp.B44M10.K0 OUT        one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

Needed: g++ with libquadmath, xz. No BLAS, no Python, no network. The program is compiled into OUT/.parts at the first call. Several calls may write into the same OUT at the same time. A tube takes about 40 ms.

## What the program does

`program/parts.cpp` writes the text of a module from a line of a short table (P55K: from a line for each box), byte for byte as in the list of the Lean sources.

1. The table gives the box, the kind of the piece of the curve and, where the zero of the line before is not near enough, a rough zero (20,485 of the 123,001 tubes). The program finds the zero of the eight equations at the
   centre of the box (`tubes.h`, 33 or 66 digits), then the zero as a polynomial of degree 6 over the box and the sixteen radii (`taylor.h`). After the search of the zero everything is whole-number arithmetic over 2^64, so
   the result does not depend on the machine. The three headers are the ones of the folders `tubes-out-of-boxes-and-rough-zeros` and `kills-of-slanted-and-bent-boxes`.
2. The numbers of the leaves (thresholds, windows, lower bounds) stand in the table as they stand in the text, in a shorter notation. They were found by a search; here they are data.
3. Everything else in the text follows from the tree of halvings: the boxes of the leaves, their names, the theorems and the imports. The library has tables of powers for some boxes (`Q12R.TB.<name>`, names in
   `program/kit.txt`); a file makes those of its other boxes itself.

`parts -sums program/kit.txt TABLE 0 1` (TABLE = an unpacked table) writes all texts of a table in memory and prints `module TAB SHA-256`; `parts -check program/kit.txt TABLE SUMS 0 1` compares with a list of such lines.

## Data

`data/<package>.<group>.xz`, one table for each of the 361 groups; the head of `parts.cpp` describes the lines. There is no other input (`INPUTS.tsv`: none). Lean reads no file and starts no program while it compiles such a
module.

## What was checked

Every one of the 110,381 texts was written once more out of this folder (`parts -sums`), and its SHA-256 is the one of the list of the Lean sources.

The stored comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning.
