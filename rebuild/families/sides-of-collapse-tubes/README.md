# Sides of collapse tubes closed for every mass of the end bodies, by trees of boxes (input 3)

A program, grade A: it writes the same text byte for byte. 15,570 files `CB2MS.<set>.<name>`.

    bash make.sh CB2MS.W1.C2F106_J010 OUT

writes `OUT/CB2MS/W1/C2F106_J010.lean`. As plain text these files take some 21 GB, this folder 7 MB.

## The text of the tubes has to be there first

A file starts from certified tubes that stand in a module of another family, and the program reads their numbers out of the Lean text of
that module. It has to lie below OUT at its path, for instance `OUT/SMT/C2F106/J010.lean`; when it is missing, the program says its name
and stops. The names are in `names/sources-<family>.xz`, and `INPUTS.tsv` says which folder gives them: 
`SMT` from `tubes-of-the-slice`, `R0O` from `finished-tubes-of-the-outer-part`,
`R0Coll` from `collision-tubes-of-the-inner-part`, `R0OD` from `certified-cells-of-further-families`,
`TCP` from `tubes-of-two-bodies-falling-together`.
For the samples they lie in `data/sources-of-the-samples`.

## What such a file says

A tube is a family of solutions of the equations of a chart for two bodies that fall together, over a box in the three real parameters
u, C, t: six centre polynomials, and radii within which the real and imaginary parts lie. It has two sides, `A` and `B`, the two signs
of a square root in the positions (`TOGPK.Join.cside .. false` and `.. true`).

* Theorem `sideA (T : ℝ)`, or `sideB`, says `RLF1.LeafCloseDXrG T` of that side: an end of a curve of solutions is closed if it is heavy
  (m4 >= 19 m0 and m0 + m4 >= T (m1 + m2 + m3 + m5)), mixed, of the class of the tube, and if its gauge point lies on the side, apart from
  two kinds of ends that other files treat: the sign class "Mono" (`GBCore.MonoAt`) and the symmetric ends (`CBG1.AnyIso`). The theorem
  holds for every real T, so the second condition falls away. Closed means `GBR9.Red9At`, an implication that ends in `False`: with
  positive masses and the further properties that its premises list, there is no such end.
* In the files whose name ends in `_A_p<k>` or `_B_p<k>`, theorem `lf<n>` says `CB2M.PcH XV ..` for one box: every zero of the tube with
  positive parameters in this box is done, that is, one of the three reasons of the predicate `XV` holds there: the cone, the small
  constant, or the phase (a few boxes have a predicate with one reason more). The file without `_p<k>` puts these boxes together by halving and has `sideA` or `sideB`.

## What the program does

The files were found by a search: take the box of the tube and look for a reason, the phase of the first equation at the end, a cone that
holds all its terms, or the size of a term, each computed with Taylor polynomials whose coefficients are whole numbers; if there is none,
halve the box along the axis that promises most. Where the tube itself is too wide, the search computes a finer tube inside it (the
namespaces `PK2.CB2R_..` in the text): the centre by Newton's method in floating point, the rest by an exact test in whole numbers. Lean
computes all bounds again; the program is not trusted.

The search took several editions of the program and some eighty runs with several limits. The trees that it found, halvings and pieces, are
in the tables now, read out of the texts themselves. The program follows them, computes the tubes and the pieces as the search did, and
leaves out the tries that failed, which makes it several times faster than the search was. 9,754 files close whole sides of tubes, 4,964 files
close single boxes of one side, and 820 short joins put these boxes together. The joins, and 32 more files whose way was not found
again, are kept as they are in `data/texts.json.xz`, and make.sh writes them out.

## Files

* `data/tubes.json.xz`, `data/boxes.json.xz`, `data/texts.json.xz`, `data/ways.tsv`: see the head of `program/one.py`. `ways.tsv` lists the
  25 ways, an edition of the program with a kind of the last digits.
* `data/sums.xz`: the SHA-256 of every published text. `data/fit_matrices.txt.xz`: the constant matrices of the fit for four kinds of processors.
* `program/one.py`: from the name of a module to its text. `program/lib/`: the search programs, `ea_cbatch_*` with `ea_gen_*` and `ea_ce*`
  for whole tubes, `ea_par_*` for single boxes, `known_tree.py` that leads them along the trees, `tubekit/` and `pk2_*` for the finer tubes
  and for the whole-number arithmetic, which is written like the Lean definitions.
* `program/kernels/`: five small C files, compiled by make.sh: `rowtest.c`, the exact test of a finer tube in whole numbers of 128 bits;
  `equations.c`, `fixed_solve.c` and `product.c`, the steps in floating point in a fixed order, which is that of OpenBLAS and numpy (both
  BSD-3-Clause, notice in the files); `same_digits.c`, see below.

Comments were taken out of the search programs, fixed paths were replaced by paths beside the program, the steps in floating point got the
fixed order, and two slow places were written anew with the same numbers. Nothing else was changed.

## The last digits

The centres of the finer tubes come from floating point arithmetic, and their last digits hung on the processor of the machine that wrote
a file: on a constant matrix of the fit, on the order of addition in the long products with it, on the steps in which small linear systems
are solved, and on the product of complex numbers. All of this is written out in a fixed order now, for four kinds of processors: a and b
with AVX-512 (AMD, Intel), c and d without. The last column of `data/ways.tsv` names the kind; one machine writes all four. `hypot` and
`abs` have other last digits in older C libraries than in glibc 2.43; `same_digits.c`, written anew for this release, gives those of 2.43
everywhere. On a processor without fused multiply-add (x86 before about 2013) numpy itself multiplies complex numbers in another way, and some
last digits differ. The program holds every text against the published sum in `data/sums.xz`; when it differs, the file is written all the
same, the program says so, and make.sh ends with code 3.

## What was compared

This folder wrote all its 15,570 files once, and every one had the SHA-256 sum of the published list. (After that only the look at
`data/sums.xz` behind the writing was added.) 89 files, at least one of every way, of every set and of every form of the last step, were also
written on a plain Debian 13 (Python 3.13.5, numpy 2.5.3, C library 2.41, gcc 14.2): 89 of 89 the same. A second test on such a system drew 244
files over all ways and made the texts of their tubes with the programs of their own folders: 244 of 244 the same.

## Time and versions

Between 1 second and a few minutes for a file on one processor, some 13 seconds on the average. Python 3.12 or later with numpy, and a C
compiler (`PYTHON` and `CC` name them). Lean 4.35.0 with `--threads=1 -DElab.async=false`.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comment of every file names a maker, a program and a date; it is part of the text and stays.
