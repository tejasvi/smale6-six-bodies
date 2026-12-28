# Sides of face tubes, closed on parts of the box

Input 3, the slice. A finished tube (module `SMT.C<class>F<cell>.<B|Q><number>`, folder tubes-of-the-slice) says that over a box in three parameters the equations of a chart have exactly one solution inside a stated box around six centres. A curve of solutions of the original problem can end at such a point, on one side of the face or on the other. This folder deals with these ends, one side of a tube at a time. Where one test over the whole box of the tube is too weak, the box is halved until a test passes on every part. The folder writes these files, 100,165 of them.

## What a file says

* `PJF.MC.<tube>P<path>` (96,726 files): a certificate of its own, with smaller radii, for one part of the box of the tube. The path names the halvings: `s`, `c`, `x` are the three axes, `0` and `1` the lower and the upper half. Theorem `tube`: for all parameters of the part there is exactly one solution inside the stated box around the new centres (a radius for the real and one for the imaginary part of each unknown). Theorem `loc`: every solution in that box lies in the inner box, whose radii the next file uses.
* `PJF.MS.<tube><A|B>` (3,439 files): one side of the tube. For every part it shows that the solution of the finished tube is the one of the new certificate (`cut`, `pass`), that a test holds there (`leaf`, `sideP`), and it joins the parts along the halvings. In 110 of these files the certificates stand in the same file; there are no files `PJF.MC` for them.

The theorem of a side, `sideA` or `sideB`, is `RLF1.LeafCloseDXrG 0 s k` (library module `RLF1.ClassLeafV1`), where `s` is the set of the limit points in the tube with `σ > 0` and `x > 0` on that side. In words: every end of a curve of solutions whose limit point lies in `s` satisfies the condition `Red9At` that the last step wants. It speaks of one class of limits (`k`) and of end masses with `19 m0 <= m4`, whatever the size of their sum (the `0`). Ends of three kinds are left out and are treated in other files: `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `GBCore.MonoAt`.

## How the texts are made

    bash make.sh MODULE OUT               one file
    bash make_many.sh NAMES OUT [JOBS]    all modules named in the file NAMES, each side computed once
    bash make.sh ALL OUT JOBS             all files, JOBS sides at a time

The texts are written to `OUT/PJF/..`. The program reads the finished tubes, 1,688 modules `SMT.*` of the folder tubes-of-the-slice, from `OUT/SMT/..`, so their texts have to be there first (`INPUTS.tsv`, `names/finished-tubes.txt`); for the samples the two tubes lie in `data/tubes`.

`program/write_sides.py` goes through one side: it cuts the tube out of its module, calls the writer `program/pj_side.py`, and puts the texts into their final form. For each part the writer takes the box in whole numbers, starts from the centre of the finished tube in the middle of the part, solves the six equations of the chart at a set of nodes, fits centre polynomials of degree 8 and an approximate inverse of degree 3, and chooses radii. (The four degrees are one step of a ladder. The table names the step of a part; where it names none, for 2,687 parts, the first step `10, 7, 12, 8` passes.) A test in integer arithmetic then repeats what the kernel will compute (`pk2k_v1.c`, compiled by `make.sh`).

Nothing is searched here. Which parts a side needs, and which of two tests is used on each, was found once by a program that halved boxes until a test passed; `data/sides.tsv` keeps the result, one line a side. The two tests:

* `+` (57,581 parts): the ratio `m5/m2` of two masses that belongs to the solution is not a positive real number;
* `0` (41,797 parts): below a certain end mass the first end equation fails, above it the energy; the three other combinations of signs are tested along with it.

The second column of the table is the form of the text (three letters, explained at the head of `write_sides.py`): the files were written over one day and the last lines of some proofs were made faster in between.

`data/rows` holds the equations of the 33 charts as Python functions.

## The same bytes on every processor

The centres and radii come from floating point arithmetic, and the files were written on processors with AVX-512. The last digits would hang on the processor in four places: the constant matrices of the fit, which numpy computes a little differently on different processors; the length of the pieces in which its library adds up long products; the steps in which it solves small linear systems; and the product of complex arrays. All four are fixed here (`program/fixed_digits.py`, the same parts as in the folder tubes-of-the-slice): the matrices lie in `data/digits`, `product.c` adds up in pieces of a stated length, `fixed_solve.c` writes out the solves step by step, and `equations.c` the equations of a chart with their derivatives. Nothing has to be set.

Tested:

* AMD (Genoa), Python 3.14.4, numpy 2.5.3: in one run over all sides, through `make_many.sh`, each of the 100,165 files came out with its listed SHA-256;
* 25 sides, 931 files, each time all of them equal: Intel (Sapphire Rapids); the AMD machine made to compute like a processor without AVX-512; Python 3.13.5 with another C library; and with numpy 2.2.6.

## What it needs

Python 3.11 or newer with numpy 2, and gcc for five small C files; the processor has to know AVX2 and FMA (since about 2013). `PYTHON=/path/to/python bash make.sh ..` chooses the Python. One thread is enough for each side; the program sets that itself.

## Time and memory

All 100,165 files took 54 minutes with 8 sides at a time on a busy machine, about a quarter of a second a file; .6 GB for each side in work.

## Compiling

Lean 4.35.0 and Mathlib as for the whole proof. A certificate takes about 20 seconds, a side up to some minutes.

## What does not repeat

The head comments name the programs and their makers and the day; they are stored in the compiled files and are written as they were. Where such a comment says "every end mass" it means the size of the end masses, as above.
