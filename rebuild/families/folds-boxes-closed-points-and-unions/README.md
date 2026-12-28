# Folds of the zero set: boxes closed, corner points, sets and unions

These are texts, not a program: 31,705 Lean files of the package `PCCNFB` (`texts.list`) and 45 files of general theorems, not written by a program (`library.list`). Each has its SHA-256 in the list of the Lean sources; `MAP.tsv` says what a file states. The certificates of the same boxes, `PCCNFB.F2L` and `PCCNFBL`, are written by the program in the folder `boxes-with-both-zeros-of-a-fold`. All of them belong to input 33.

Packed the texts take about 0.26 GB, some 8 KB a file (measured on 140 of them, drawn from every kind).

## What a file says

Over some masses two solutions of the equations come together and vanish: a *fold*. Near a fold no tube with one solution in it can be continued, so both solutions are followed at once. A part of a fold is described by a *chart*: a polynomial sheet with three parameters, `dl` (across the fold, zero on it) and two along it; the two solutions are `c + h v` and `c - h v` with `h^2 = D`.

A name is `PCCNFB.<kind>.<chart>...`:

* `Ch`, `Link`, `Fb2`, `LinkFb2`, `Cc` with a chart: the chart, the proof that the straight-line programs compute its equations, and the checks of its boxes;
* `F2.<chart>b<number>`: one box of the three parameters is closed. From the certificate of the same name in `PCCNFB.F2L` follows a tube with both solutions over an exact box, and a test excludes both of them for the problem;
* `Tp.<chart>_P<number>`: corner points, exact masses at which neighbouring boxes meet, with both solutions in the tubes of all these boxes;
* `Ts.<chart>_...`: one tube over the union of a set of boxes, joined at such points;
* `Jn`, `Un`: joins of these sets and the union of all sets of one fold;
* `TabRc`: a chart written around another centre; `Dk`: two discs that hold the two solutions at one contact mass.

## Where the numbers come from

The boxes were searched: a program halves a box along one axis until the certificate and the test pass. The corner points are exact fractions of small height inside the overlap of the boxes. The texts hold everything that Lean needs.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1; compiled with `--threads=1 -DElab.async=false`.

## What does not repeat to the byte

Nothing known for the texts.
