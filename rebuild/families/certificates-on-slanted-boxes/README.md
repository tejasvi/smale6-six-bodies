# Certificates on slanted boxes

31,972 of the 31,977 modules `SLQ...` are written by the program in this folder, byte for byte. (The other five, named in
`texts.list`, are short files of another kind that share the package name; they go out as texts.) Most texts have 1 to 3 MB,
because the digits of the polynomials are written out; the records from which they are made take a small part of that.

## What a file says

Along a curve in the region of the three mass parameters (rho2, rho3, s) solutions of two groups run through e = 0 together. Near it the region
is covered by slanted boxes: rho3 and s are taken relative to a line in rho2, so that a box can follow the curve. `SLQ.<cover>.S<number>`
holds up to 24 certificates for one solution each, `SLQ.<cover>.P<number>` up to ten certificates for two solutions that lie close together.

* `c0_pc`, `c0_h`, `c0_S`: middle, half widths and the two slopes of the box.
* `c0_X`, `c0_Y`: centre and approximate inverse of the linear part, polynomials in the three parameters with whole numbers
  as coefficients; `c0_rR`, `c0_rI`: the radii of the tube.
* `c0_ok`: the kernel repeats the parametric Krawczyk test for the whole box in whole numbers: for every point of the box
  there is one and only one solution in the tube.
* `c0_t1` (single): a quotient that has to be a ratio of real masses is not real at the solution, so neither sign of its lift belongs to real masses;
  `c0_kill_A`, `c0_kill_B` (pair): the same for each sign of the lift and both solutions.
* `c0_ch`, `c0_chart`, `c0_charts`: the ranges of the solution in the unknowns of a chart. By these the glue files (`SLG...`) tell two solutions apart.

For a pair the unknowns are the middle of both solutions and the square of half their difference; a product test shows that two unknowns that stand
in denominators, e and d35, vanish at neither of the two solutions.

## The program

`bash make.sh MODULE OUT` writes one module. `python3 -B program/write_boxes.py --cover COVER OUT` writes all modules of one cover.

* `program/single_boxes.py` and `program/pair_boxes.py` repeat the whole certificate in whole numbers before they write it: they
  make centre and inverse from the start values by Newton steps on Taylor models, run the test, and make a radius larger where a
  row fails. A text is written only when every test passes. All other modules are the parts of this computation, named after the Lean
  modules whose integers they repeat.
* `program/fast_products.c`: the products of Taylor models in C. It is compiled on the spot when a compiler with `_BitInt` is there
  (gcc 14, clang 16 or later); without one the Python code gives the same integers, some twenty times slower.
* `data/modules.tsv.xz`: module, kind, cover, numbers of its records, one or two files. A letter behind the number of files tells how radii are made larger when
  those of the record fail in the exact test: none = only the failing ones, an eighth above what their row needs; `q` = the same, a quarter; `w` = all of
  them anew. Three editions of the program wrote the first round of files within some minutes.
* `data/covers/<cover>.jsonl.xz`: one record a line: kind, number, name, middle and half widths of the box (over 2^64), slopes (over
  2^40), width of a slot, degrees, start values of centre and inverse (over 2^64), radii, and for pairs the number of the unknown whose difference is taken as the unit.

The records were found by a search that is not in this folder: it followed the curve in floating point, laid the slanted boxes and
halved a box until its certificates passed. Nothing of the proof rests on it.

## Versions and time

Python 3.11 or later, its standard library only. The program reads nothing outside of this folder (`INPUTS.tsv`: none). No floating point result enters a text except the few that the program
makes from exact integers itself (a square root and a turn, both rounded and then checked exactly).
With the compiled products a file takes some 12 s on an idle machine (24 single certificates; a pair certificate takes about three times as long as a single one),
all files together some 105 processor hours; on a machine with two threads a core in use, twice that. By the Python code alone: about 30 s a single certificate, 80 s a pair.

## What was compared

All 31,972 modules were written again with this folder, on two machines with AMD processors. Every text has the SHA-256 of the list of the Lean sources; none came out different.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0; a file takes some two to five minutes and up to 10 GB.

## What does not repeat

The head comment names the program that wrote the file and its maker, as they were called then. The compiled files store it, so it
stays.
