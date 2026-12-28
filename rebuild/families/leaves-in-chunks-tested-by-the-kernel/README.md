# Leaves of one covering, with their computed rectangles

A program with its tables. It writes the 59,805 Lean files `K5T1P.<table><part>C<chunk>` of input 3: 50,767 files with leaves (`names/leaves.txt`), whose numbers the program computes, and 9,038 files with checks of single records (`names/checks.txt`), which stand here as packed texts. The files `K5T1L`, `K5T1F` and `K5T1Y` above them join the chunks to rows and to the whole covering; from there the way goes to `HREST.ClosedAllV1`.

## What a file with leaves says

A leaf is a small box in six real variables, with labels that choose signs and third roots of unity. A register program, a list of 112 to 1,520 steps (sums, products, inverses, square roots, cube roots), computes complex numbers from the six variables. The facts of a leaf name some registers, and for each a rectangle in the complex plane: at every point of the box the register stays inside it. A file has up to 200 leaves:

* `L<i>`: the leaf, its labels, the number of the program, the box as middles and half widths in units of 2^-64, and the facts;
* `c<i>`: the kernel evaluates the test (`leafChk`, `leafChk2`, `leafChk3` or `leafChk4`) and it answers yes: it runs the program over the whole box with models of second order in whole numbers and holds the rectangles against the result;
* `subs`, `chunk_chk`: all leaves of the file as one list, and every one passes.

## What a file with checks says

A record is a box of two of the variables with its labels and a certificate: for each of the other unknowns a polynomial of degree six (`b<i>`, exponents, whole number, power of two) and a radius. `chk<i>`: the kernel evaluates the test `subChkT..` on it and it answers yes. `eps<i>`: at the polynomials themselves, without the radius, some registers of the program stay in the rectangles that stand there. The polynomials come from fits, so these files are not computed again; `data/texts` has them as they are.

## The tables

Nearly all of a text are the numbers of the rectangles, and these follow from the box: they are the enclosures that the test itself computes, each widened by one unit of 2^-64. `program/facts.c` does the same arithmetic, step by step, and comes to the same whole numbers. So the tables keep only the boxes, the labels and the names of the leaves.

* `data/files/<number>.xz`: one line a file; the form of a line stands at the head of `program/leaf_text.py`.
* `data/texts/<number>.xz`: the files with checks, one behind the other. `data/index.tsv`: the first name of every table.
* `data/programs.txt`: the register programs, one step a line, as they stand in the files `RedProg..` and `DPLit..` of the library `K5T1`.
* `data/sums.tsv.xz`: SHA-256 of every text.

The 50,767 files with leaves are 11.2 GB of text with 10,009,705 leaves; their tables have 111 MB. The 9,038 files with checks are 2.0 GB of text and 256 MB here.

The boxes were cut by a search that is not part of this folder. Nothing depends on it: Lean checks every leaf, and the files above check that no part of the covering is missing.

## Use

    bash make.sh K5T1P.c4f0C0 out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer, no other library) and a C compiler with 128 bit whole numbers (gcc or clang on a 64 bit machine) have to be there; `make.sh` compiles `program/facts.c` into a temporary folder. One file takes about a second; all 59,805 took 25 minutes with 8 processes on a machine that had other work. This was done in a plain Debian 13 (Python 3.13, gcc 14.2, no other package), and every text was the published one.

Every text is held against `data/sums.tsv.xz` as it is written; if one differs, the program says its name and ends with 1.

## Same bytes on every machine

The program uses whole numbers only, no floating point number anywhere.

## Heads

The comment at the head of a file names the program that printed it and its list of leaves; these short names have no other meaning.

## Compiling

Lean 4.35.0. The files read nothing but their imported modules and start no program. The option `-DElab.async=false` was the usual one; for these files it was not written down.
