# Leaves of the collar chart

A program that writes 7,864 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the number files `TCornerX1.XColLeaf..` of input 33, by way of the packages `XCU#`, `XCTH#` (# stands for a number) and `STBPA`.

**It computes most of the numbers anew and takes the others from a table.** A leaf has 762 numbers and nine polynomials. The table holds 60 of these numbers: its box, the solution at the centre of the box, 18 radii and the 18 numbers `ell<i>`. The other 702 numbers and the polynomials were once found in floating point from box and centre; `program/leaf.c` does the same steps in the same order and comes to the same last digits. Every text that the program writes is compared with its SHA-256 before the program ends.

The folder `leaves-of-the-corner-charts` does the same for other charts near this corner.

## Why a program and not the texts

Packed, the texts take some 0.5 GB, the tables here 0.02 GB. Packing programs do not find the reason: the numbers of a leaf hang together by equations, not by their digits.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/leaf.c`: the solution at 18 points around the centre by Newton's method, its first and second change over the box, the inverse of the derivative and the change of the inverse. `program/charts.inc`: the equations of the chart and their derivatives. `program/linear.c`: a complex system with 9 rows and the inverse of a real matrix with 18 rows, both in two forms. `program/power.c`: `x ** n`. `program/fused.h`: product and sum with one rounding, also for processors without that instruction.
* `program/items.py`: the integer `P<i>` and the list `QL<i>` of a leaf out of its numbers in the table. `program/table.py`: the form of the tables. `program/print_texts.py`: the program itself.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/leaves.book.zst`: blocks of up to 64 texts.
* It needs nothing from other folders (`INPUTS.tsv`: none).

## What it needs

Python 3.8 or newer without any further package, `zstd`, and a C compiler (`cc`, or the one that `CC` names). `make.sh` compiles the C files once, into `program/leaf.so`; when that folder cannot be written, into `OUT`.

The last digits depend neither on the processor nor on the C library: every operation is written out, there is no matrix library, no special instruction is needed, and the only function taken from outside is the square root, which is exact everywhere. `program/power.c` follows the GNU C Library and is under its licence, LGPL 2.1 or later (`program/LICENSE_LGPL.txt`); `linear.c` keeps the order of operations of OpenBLAS and numpy, whose notice stands in its head.

The numbers were first found on two kinds of processors, with and without AVX-512, on which numpy works in another order and comes to other last digits. `leaf.c` has both orders, and the table says for every leaf which one it is.

## What a file says

A leaf is a small box of three parameters (`nu`, `S`, `ep` with `nu^6 = 7/16 - t`) in the collar chart `STB2L.XColL`, with a certificate that there is one solution over it. A file holds 5 leaves, a few files fewer, 39,262 in all. It begins with the nine equations of the chart as terms (`N<k>`, `R0` to `R8`) and two proofs that they are those of the library (`F_eq`, `FS_eq`). For each leaf:

* `P<i>`: its numbers, packed into one integer (762 fields of 128 binary digits, each with 2^127 added): box, centre, radii, the change of the solution over the box, the matrix of the inclusion and its change, `ell<i>`; `QL<i>`: nine polynomials of the chart;
* theorem `D<i>_ell` (`C147LB.ellOK`): the kernel computes the rows of the Krawczyk inclusion with tight radii and they close;
* theorem `D<i>_hQ`: a check of the form of the nine polynomials (`vb 3`);
* theorems `D<i>_kill`, `D<i>_killW`, `D<i>_h1`, `D<i>_sep2`, `D<i>_sep3`, `D<i>_ball`, `D<i>_root` (all `C147LB.posTc`): the real part of a polynomial is positive on the whole box. That excludes an end there in two ways, separates the bodies, and gives a ball and a root for the solution; `R2_<i>` is the number that belongs to the ball.

## Where the numbers come from

The boxes, the solutions at their centres and the radii were searched in floating point and with whole numbers; that search is not in this folder, its results stand in the table. The proof uses only the integers in the files and the tests that Lean computes on them; another search would find other numbers that serve as well.

The solution at the centre stands in the text times 2^80, rounded. For a number above 2^-27 that is the double precision number itself. Of smaller ones the last binary digits are lost in the text, and some of the leaf's other numbers hang on them. For 3,906 of the 39,262 leaves the table therefore holds corrections too, 50 numbers for a leaf on the average; 20 leaves stand in the table with all 762 numbers.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13, gcc 15.2 and zstd 1.5. One text takes about a third of a second, called one by one; all of them take some fifteen minutes on one processor, twenty seconds on 64.

## What does not repeat to the byte

Nothing: all texts are the same byte for byte as those from which our compiled files were made. The first comment of each file names its maker; this short name has no other meaning, and since the comment is stored in the compiled file it is left as it is.

## How it was checked

Every one of the 7,864 texts was written once by the program of this folder as it lies here (`make.sh`), and its SHA-256 is the one in the list of the Lean sources. That was on an AMD processor with AVX-512, with the library compiled by gcc 15.2. 303 texts drawn from the whole list were written once more on an Intel processor in a bare Debian 13 (gcc 14.2, Python 3.13.5), 1,966 with a C library that gave a wrong last digit in every other function on purpose, and the same 1,966 with a C library that was kept from using fused multiply-add: all with the same sums.
