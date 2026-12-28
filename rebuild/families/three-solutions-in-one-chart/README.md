# Three solutions in one chart

This folder writes 4,666 Lean files byte for byte: 2,877 whose names begin with `EKTQ.` and 1,789 whose names begin with `EKT3.`. They belong to input 3 (curve I).

## What the files say

Where three solutions of the equations come close to each other, they are followed together. The system then has eighteen unknowns: `a`, `rho2`, `rho3`, the three coefficients of a cubic g^3 + A g^2 + B g + C
whose roots belong to the three solutions, and four further numbers of each solution, written as quadratic polynomials in g. The three real parameters are Re p, Im p and s. A file holds one or two such groups `r<k>`,
each over one box:

* `r<k>_ok`, `r<k>_tubeN`: the kernel computes a Krawczyk test (`checkE`) and the rectangles (`rcN`); it follows (`P55L.TubeN`) that at every point of the box there is a zero of the system in the tube, that it lies
  in the rectangles, and that it is the only one in the tube.
* `r<k>_recF`: the digits `r<k>_T` are those of the centre polynomials.
* `EKTQ`: `r<k>_c`, the test `EKC3.grpB` of the whole group on these digits: a tree of sub-boxes with its leaves, computed by the kernel; the files `EKLQ` use it.
* `EKT3`: `r<k>_c`, the test `EKP3.chk3`: a tree that halves the box, with a half plane for each of the two lifts at every leaf; it excludes the group by the sign of a mass. The 94 files `..T<n>` have
  the certificates without this test; other files exclude those groups.

## How to write a file

    bash make.sh EKTQ.I3.M0 OUT             one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

Needed: g++ (x86-64, with libquadmath) and xz. The program is compiled into OUT/.expand at the first call. Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is another, the scripts end with a fault.
A file takes about a second. Several calls may write into the same OUT at the same time.

## What the program does

The files hold 3.2 GB, the data of this folder 2 MB: the numbers of a record follow from its box and a rough zero. A block in `data/` holds the texts with these numbers taken out (`program/texts.h`): the centre, the
inverse, the radii, the rectangles, the digits. What stands there is the name of the system, the width of a digit of the inverse with the number of low bits that are left out, and 36 rough numbers of two digits (three in
16 records), or `=` where the zero of the record before is near enough (3,947 of the 8,811 records). The box, the tree and the discs of the group stand in the text. From there:

1. the zero at the centre of the box with 33 digits, or with 66 where an error estimate or a rounding close to one half asks for it, and the inverse of the Jacobian; both rounded to multiples of 2^-64 (`zero.h`);
2. Newton steps on polynomials with whole-number coefficients over 2^64, the arithmetic of the kernel's test (`taylor.h`): the zero as a polynomial of degree 6 over the box, the inverse as one of degree 3;
3. the 36 radii: the smallest that pass the test, times 9/8, plus 2, by sixty rounds in double in a fixed order, tested with whole numbers;
4. the rectangles, and the text (`record.h`).

`program/equations.txt` has the three systems as lists of 536 to 638 instructions, as in the modules `P55L.PC1QCpV1`, `P55L.PC1QCmV1` and `P55L.PC1TmV1`. The trees and discs were found by a search with whole numbers;
they are data here.

## Data

* `data/index.tsv.xz`, 4,666 lines: module, block, SHA-256 of the text.
* `data/b0001.xz` to `data/b0060.xz`: the blocks, some 78 texts each.
* `samples/`: four texts, as make.sh writes them.

## How it was checked

The program wrote every text of every block, and each of the 4,666 texts has the SHA-256 of the list of the Lean sources. `expand -check program/equations.txt BLOCK SUMS` (BLOCK = an unpacked block, SUMS = lines
`module TAB sha256`) does the same for one block in memory.

## What Lean reads while it compiles such a file

Only its imports.

## Heads

The comment at the head of a file names the program and maker that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
