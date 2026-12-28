# near-root-leaves-own-boxes

Lean texts of the leaves NPGPML.PMmr.., MPmr.., PMmf.., MPmf.. and of their files in NKW2 and NPGPMB.

A leaf belongs to one start box: a box in the three parameters (tau, m2, t) and one root of the reduced
problem near which the solutions are counted. The name holds both: PMmrB1o128x135o512x155o256x1o128x1o512x1o256r2
is the box with centre (1/128, 135/512, 155/256), half widths (1/128, 1/512, 1/256) and root 2; PM and MP are the
two orders of the signs of the labels. Over such a box the equations have 120 solutions. The files of the leaf hold
a tube for each of them (a polynomial centre, an approximate inverse and radii, all as whole numbers), the
kernel's checks that each tube holds exactly one solution and that this solution is excluded, and the proof that
the 120 tubes are apart, so that none is left out. Where one tube over the whole box is not possible, the box is
halved for this solution alone: these are the "own boxes" of the name. Two solutions that meet on a curve inside
the box are one class of weight two along that curve.

## Use

    bash make.sh NPGPML.PMmrB1o128x135o512x155o256x1o128x1o512x1o256r2V1 OUT

writes this file and others of its leaf below OUT. PYTHON names the interpreter (python3 with numpy and
python-flint), PROCESSES the number of processes (4), CC the C compiler (gcc) for four small helpers. The program
compares every text with the SHA-256 of the published list (`data/sums.tsv.xz`) and says so; exit code 3 means that
some texts have other last digits than the published ones.

## Two ways

**A. From the start points** (20,822 leaves, 250,614 files). The numbers are computed anew.

1. `program/make_records.py`: from the start points of the 120 solutions to their records. See RECORDS.md.
2. `program/prepare_a.py`, `prepare_b.py`, `prepare_c.py`: from the records to one file of whole numbers: the tube of
   the unknown that all solutions share, the hulls of the tubes and the order of the tests that hold them apart.
   `data/pairs/` holds the table of the boxes along the curves on which two solutions meet.
3. `program/write_texts.py`: the Lean files. One writer, four switches, each gives back what an earlier edition wrote:
   the number of the edition in the first comment, a word in that comment, one line of the base files, the old name of
   a low box. `write_08.py` is one earlier edition as it ran; it holds the solutions of the last chart apart in another way.
4. `program/cut_sides.py`: long files of side checks in parts.

`data/leaves.tsv.gz` says for each leaf which preparation made it, the edition number in its first comment, how it was
cut, and whether its last fitted numbers were made with or without AVX-512.

**B. Out of tables** (2,822 leaves, 94,034 files). The records of these leaves were not kept, or the boxes along a
curve are oblique and were found by a long search, or twelve of the solutions are followed in another chart, or the
leaf is so large that way A takes hours. A block holds up to 24 files of one leaf: `data/tables_text.xz` their lines
as they stand; `data/tables_numbers.gz`, as hexadecimal digits packed by `small_numbers.c`, for each tube its zero at
the centre of its box (24 binary digits a number), its radii and small corrections; `data/tables.index.tsv.xz` the
places. `program/leaf_code.py` computes the tube from them: Newton steps along a torus around the box, Fourier sums,
the inverse of the Jacobian matrix, each number rounded as the search rounded it, plus the correction, mostly 0, else
some units in the last place. A tube that was carried over from a larger box is computed there and expanded exactly
over the part. The key polynomials follow by whole-number arithmetic; the other lines of the texts are stored as they
are, and so are the few tubes that this does not reach. This program is not the search; it prints what the search
found. Its floating-point part (`tube_numbers.c`) uses only additions, subtractions, multiplications and divisions in
a fixed order, no library function, so it gives the same bits on every processor.

## What comes out

All 344,648 files come out with the SHA-256 of the published list.

`make.sh` wrote every one of them once more with nothing but this folder (the four small helpers compiled beforehand from
their sources in `program/`), way A from the start points, way B out of the tables, on processors with AVX-512, and every
text had the published sum. 5,773 files of way B were written on a processor of another maker too. On one without AVX-512
59 leaves of way A, over all kinds, and 40 blocks of way B were tried, 1,205 files: the same texts.

`names/` and `MAP.tsv` say which file is of which kind. The first comments of the files name a program and a maker; they
are part of the texts and of their sums.

## What does not repeat, and why

Way A: the records are found in floating point and then rounded, so their last digits depend on the processor. With
AVX-512 all of them come out. Without it only those come out that were made without it: 10,187 leaves with 102,137
files. The other 10,635 leaves need AVX-512; on another processor the program says so and ends with code 3. It sets the
right kind by itself where the processor allows it.

Way B does not depend on the machine.

Versions: Python 3.14.4 with its own C library (glibc 2.43), numpy 2.5.3 with its OpenBLAS 0.3.34, python-flint 0.9.0.
Tried in a bare Debian 13 too (Python 3.13.5, glibc 2.41): the same texts.

## Time

Way A: half of the leaves take less than 300 processor-seconds, nine in ten less than 700, the largest one 2.4 hours.
Way B: a second to a minute for a file with the other files of its block (at most 24).

## What Lean reads while it compiles such a file

Only the imported modules. No data file, no other program. Option: -DElab.async=false.

## The assembler texts

In `program`: assembler texts that the compiler gcc 15.2.0 wrote out of C and C++ sources of ours, for readers without that compiler. Pieces of its run-time library may stand in them: GPL-3 with the GCC Runtime Library Exception 3.1, which allows to pass on what the compiler writes; both texts stand in THIRD_PARTY of this release.
