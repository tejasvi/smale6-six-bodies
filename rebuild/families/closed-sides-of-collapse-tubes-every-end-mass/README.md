# Sides of collapse tubes closed for every mass of the end bodies, input 3

A program, grade A: it writes the same text byte for byte. 23,566 files `C1MS.<set>.<source>_c<k>`.

    bash make.sh C1MS.th3ax.th3a_49_c3 OUT

writes `OUT/C1MS/th3ax/th3a_49_c3.lean`.

## The text of the tubes has to be there first

The program reads the numbers of the tubes out of the Lean text of the module that holds them. `data/modules.tsv` names it for every file (fourth column): 4,353 modules `TCP..`, which the program in the folder `tubes-of-two-bodies-falling-together` writes; they have to stand below OUT at their path, for instance `OUT/TCP/th3a_49.lean`. The 21 modules `R0OD..` and `R0OA..` that 76 files need, and the two `TCP..` of the samples, lie in `data/tubes/`. When a text is missing, the program says its name and stops.

## What such a file says

A tube is a family of solutions of the equations of a chart for two bodies that fall together, over a box in three real parameters: six centre polynomials, and radii within which the real and imaginary parts lie. It has two sides, `A` and `B`, the two signs of a square root in the positions (`TOGPK.Join.cside .. false` and `.. true`). Theorem `sideA (T : ℝ)`, or `sideB`, says `RLF1.LeafCloseDXrG T` of that side: every heavy mixed end of a curve of solutions, of the class of the tube, whose gauge point lies on the side is closed. Heavy means m4 >= 19 m0 and m0 + m4 >= T (m1 + m2 + m3 + m5); since the theorem holds for every real T, the second condition falls away.

## What the program does

It takes the box of the tube and looks for a reason: the phase of the first equation at the end, a cone that holds all its terms, or the size of a term, each computed with Taylor polynomials whose coefficients are whole numbers, first of degree 4, then 6 and 8. If there is none it halves the box. Where the tube itself is too wide it computes finer tubes inside it (the namespaces `PK2.CB2R_..` in the text): the centres by Newton's method in floating point, the rest by an exact test in whole numbers. Lean computes all bounds again; the program is not trusted.

## Files

* `data/modules.tsv`: module, edition of the generator (7 or 10), form of the last digits (a or b, see below), module of the tubes, the tubes with their sides. This table was read out of the texts themselves.
* `data/fit_matrices.txt.xz`: the constant matrices of the fit, in both forms.
* `program/write_sides.py`: from a line of the table to the text.
* `program/e7/` and `program/e10/`: the two editions of the generator.
* `program/twin/`: the whole-number arithmetic, written like the Lean definitions. `program/kernel/`: the search for a finer tube, with four small C files: `pk2k_v1.c` for the exact test (whole numbers of 128 bits; where they do not suffice the Python arithmetic takes over), and `equations.c`, `fixed_solve.c` and `product.c` for the steps in floating point.

Comments were taken out of the programs, fixed paths were replaced by paths beside the program, and the steps in floating point got the fixed order that is described under "Time and versions"; nothing else was changed.

## What was compared

All 23,566 files were written again with this program and held against the published list of SHA-256 sums: every one is the same (AMD processors with AVX-512, Python 3.14.4, numpy 2.5.3). Besides, 214 files, at least one of each of the 32 sets, were written as on a processor without AVX-512, and 54 files under Python 3.13.5 with numpy 2.2.6 and without python-flint: all the same as well. The run over all files had python-flint; the one line that takes Python's own whole numbers where this package is missing (`except ImportError: fmpz = int` in `ea_fast_v1.py`) was added after it, and the 54 files were written with it.

## Time and versions

On a busy machine half of the files took less than 5 seconds each, nine of ten less than about a minute, the longest 38 minutes; all together some 170 processor hours. Python 3 with numpy, and a C compiler (`PYTHON` and `CC` name them; `PK2K` names a library already compiled, which saves time when many files are written). With the package python-flint the long products of whole numbers are faster; without it Python's own whole numbers do the same. Lean 4.35.0 and Mathlib as for the whole proof.

The last digits of the finer tubes come from floating point arithmetic, and they hung on the processor of the machine that wrote a file: on a constant matrix of the fit, on the order of addition in the long products with it, on the steps in which small linear systems are solved, and on the product of complex numbers. All of this is written out in a fixed order now: the matrices stand in `data/fit_matrices.txt.xz`, the steps in `program/kernel/*.c`. The third column of `data/modules.tsv` says which form a file has, a as on AMD processors with AVX-512 (23,439 files), b as on Intel processors (the 127 files of the sets `ET1` and `ET2`); one machine writes both. The bytes were the same with and without AVX-512, and with numpy 2.5.3 under Python 3.14.4 and numpy 2.2.6 under Python 3.13.5. On a processor without fused multiply-add (x86 before about 2013) numpy itself multiplies complex numbers in another way; there `make.sh` writes the file, says that its last digits differ from the published ones, and ends with code 3.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker, a program and a date; it is part of the text and stays.
