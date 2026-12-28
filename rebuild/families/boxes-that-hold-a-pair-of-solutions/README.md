# Boxes that hold a pair of solutions

One program writes the package `PZPB` of input 33: 30,467 Lean texts, 16.7 GB. They come out byte for byte: `python3 program/print_texts.py names` lists all modules with the SHA-256 of their texts, and the program compares each text with its sum before it writes it.

## What the texts say

Near a curve of double solutions two solutions `u`, `u'` of the ten equations of a chart lie close together. They are followed as one object: `u = c + h w`, `u' = c - h w` with `h^2 = D`. One entry of `w` is fixed to 1, so there are twenty unknowns: ten for the mean `c`, nine for the direction `w`, and `D`. For these unknowns the solution is simple, and an ordinary certificate works across the curve where the two solutions meet. The three real parameters are ratios of the four masses `m0 <= m1 <= m2 <= m3`: `v = m0/m1`, `r = m2/m1`, `s = (m0 + m1 + m2)/m3`.

* **Boxes** (26,054 modules, names `w..`, `K..`, `F..`, `BD1R..`, `SSG..`): at every point of a box of parameters there is exactly one solution `(c, w, D)` within the given radii around a polynomial centre (theorem `tube`). The kernel checks the test of the twenty equations (`check_row`) on the numbers of the text.
* **Facts** (4,352 modules, names `Fact..`): for up to eight boxes each, and for every box once, what follows for the pair. There is a closed set `T` of masses and unknowns whose solutions of the ten equations are exactly the two of the pair (`zeros`, `mem_T`), at most two over every mass point (`two`, `count`), with one bound for all unknowns (`bdd`). And every solution in `T` fulfils a criterion: `hold_kill` with the three inequalities `TriHoldQ` for 24,474 boxes, `T1_kill` with the condition `T1P` for 1,580. By this criterion the packages above rule both solutions out.
* **Kit** (61 modules): the six forms of the chart (which entry of `w` is 1), the link between the twenty equations and the ten equations of the chart, and the theorems that the facts apply.

## How it is called

    bash make.sh PZPB.F18F10 OUT        writes OUT/PZPB/F18F10.lean
    bash make.sh all OUT 8              all texts with 8 processes (16.7 GB)

It needs `python3` (3.9 or newer, no further packages) and a C++ compiler (`c++`, or the one named in `CXX`), which is used once, for `program/coefficients.cpp`. On a machine without a compiler, compile it elsewhere with the line at the top of the source and name the program in `COEFFICIENTS`. A box takes about 0.15 seconds; all 30,467 texts took nine minutes with 8 processes.

## Where the numbers come from

The certificates were found by a search: a box was halved until its test passed. This folder is not the search; it holds what the search found, and `program/coefficients.cpp`, which computes the 22,600 coefficients of a box text once more from the box and one root of the equations (Newton's method at 1,331 nodes, then a least-squares fit of the solution and of the inverse Jacobian matrix). The search did the same in double precision with another order of the operations; so its coefficients differ from the recomputed ones in the last places. The tables hold these differences, about 38 KB for a text of 650 KB.

* `data/books/`: the boxes, about 100 in a file: parameters, root, radii and differences; the form is described at the top of `program/print_texts.py`.
* `data/fit_a.xz`, `fit_b.xz`, `fit_c.xz`: the eleven nodes on an axis and the matrices of the fit, as three kinds of processors computed them during the search. A book says which one belongs to a box.
* `data/systems.txt`: the twenty equations in their six forms as lists of steps.
* `data/pattern.txt`: the text of a box with places for the numbers.
* `data/others/`: the facts and the kit as they are. Neutral head: in all facts and in 11 texts of the kit a note on the origin of the text was taken out of the head comment, on the same number of lines; nothing else is changed. `data/new_sums.tsv` lists these texts: module, SHA-256 of the published text, SHA-256 of the text that is written here. The boxes have their published text to the byte.
* `names/`: the names of the three kinds.

The program reads nothing outside of this folder (`INPUTS.tsv`: none).

## What repeats

`coefficients.cpp` uses only additions, subtractions, multiplications and divisions of doubles in a fixed order. With `-ffp-contract=off` (the program sets it) every optimization level and every width of the vector unit gave the same bits. With fused operations, or with `-ffast-math`, it gives others; then the program says so and writes nothing.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Lean reads nothing but the imported modules while it compiles these texts.
