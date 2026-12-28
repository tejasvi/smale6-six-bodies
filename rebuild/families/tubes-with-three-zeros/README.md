# Tubes with three near zeros

The program writes 15,236 Lean files: `ZF9.<tube>.*` for the 17 tubes `k00` to `k11`, `l00`, `l01`, `u00`, `u01`, `u02`. They belong to input 33.

## What the files prove

Along a line of the outermost region three zeros of the reduced equations stay close together. A tube `LBHK.F09<tube>` (another family of files) holds them: for every mass of a box of masses there are at most three zeros in a small disc, and the other unknowns follow from one complex number xi up to stated errors. What is left is one equation, the free row R(t, xi) = 0. The files here show for each tube:

> every zero in the tube has the property `ZF9.MixZ.QZ`.

In words: take any solution of the position equations of the four bodies at this zero, with positions X_k relative to the centre of mass, any numbers y_k with y_k^2 X_k = 1, any signs a_k, b_k and any mu > 0 that satisfy the first relation S(a) + i mu S(b) = 0, where S(a) is the sum of m_k a_k y_k (masses in units of the first one). Then the linearized equations of the four bodies, with the right-hand side that these numbers give, have no solution. So either the first relation fails for all signs, or the linear system fails. This is the hypothesis of the theorem `GBC127A1.TP.killAt3_of_HQ`, which excludes the case.

For `k00` to `k04` and `k11` this holds for all masses of the tube (theorem `ZF9.<tube>.kill` in the file `ZF9.<tube>.W`), for the others for the strips of masses that the neighbouring cells need (`ZF9.<tube>.V4.kill` in `ZF9.<tube>.V4.W`). The file `ZF9.<tube>.V4.S` states it together with the facts about the tube.

* `Dat`, `Rv`, `Rs`, `P0` to `P10`: the 33 expressions of the chart and the free row as polynomials in the masses and xi, and the proof that they are those of the tube up to the stated errors
* `B<ijk>_<n>`, `V4.C<ijk>_<n>`: small boxes of the masses. Over 9,049 of them the zeros are held in small cells of the disc: three, one for each zero (7,391 boxes), or, where two zeros can meet, 8 to 19. Over the others the whole disc is cut into rectangles. Every cell passes a test in whole numbers: the first relation fails for all signs, or, for the signs where it may hold, a matrix shows that the linear system has no solution
* `B<ijk>`, `V4.C<ijk>`: one of the 4 x 4 x 4 start boxes, put together from its small boxes
* `Wl`, `Ws`: the walls, that is the part of the masses that is treated, and the proof that the strips lie inside
* `Tr`, `W`, `V4.S`: all start boxes joined, the theorem of the tube, the theorem for the strips

In the tubes `k05` to `k10` the strips were widened after the first run. The files with a `C` are what was added then; the finished small boxes of the first run are used again. In `k06` one box of the masses is left out, because the strips never come there (`hole` in `V4.Wl`).

## Use

    bash make.sh ZF9.u02.V4.W OUT          writes this one file
    bash make_many.sh NAMES OUT            writes every file that is named in the file NAMES, side by side
    python3 program/write_tube.py data OUT -j 8 k05        writes a whole tube

Python 3 with its standard library is enough; no other package, no network. Measured on a busy machine: one file at most three seconds, a whole tube with six processors 3 to 25 seconds, `l00` half a minute, `l01` a minute and a half.

## The data

`data/<tube>/tube.json.xz`: the polynomials, their error bounds, the walls, the strips. `data/<tube>/<ijk>.txt.xz`: what the search found for one start box, one record a line, the fields separated by tabs, `|` in place of an end of line inside a Lean term:

    F file kind                            a file begins (kind: only the words of its head comment)
    L number box n moving quotient zeros   a small box; n = how many of the 33 expressions it needs; the zeros as functions of the masses
    c cell                                 the numbers of the test of one cell, in the order of the cells
    G number name box n                    a small box whose disc is cut into rectangles
    P part rectangle tree                  one part of it: x, y = halve, o = outside the disc, v = no zero, k = a cell (its c line follows)
    J file tree                            the join of the start box: 0, 1, 2 = cut of that mass variable, then the names of the small boxes; w, h, s, q: outside the walls, inside the hole, box of another family, rectangles

The numbers were found by a search in floating point: the zeros by polynomial fits over 27 masses of a box, the matrices of the tests by inverting a matrix in double precision, then rounded to 2^-40. The program here does not search. It computes everything else in exact whole numbers: the coefficients of all expressions over each box, their values on each cell, the joins, the walls and the pieces of the strips. The results of the search were kept only for a part of the tubes; the numbers were read back out of the Lean texts of all 17, and the texts written from them are the same.

## What does not repeat

Nothing: the same text byte for byte on every machine. Floating point is used as a first guess for a root that is then corrected in fractions, and to print the walls in one comment.

neutral head: the comment `/-! .. -/` at the head of our own files names a working name of the maker; here it says `generated by write_tube.py`, in the same number of lines. Lean stores this comment, so a file compiled from these texts differs from ours in that comment and in nothing else. All 15,236 texts were compared: with the old comment put back, each has the published SHA-256 of our Lean text. `sums.tsv.xz` holds the SHA-256 of every text as this folder writes it.

## Lean

Lean 4.35.0, Mathlib at commit 56a005855ea1; options `--threads=1 -DElab.async=false`. (Most files with small boxes were compiled with `-Dlinter.all=false` as well; many of them were compiled both ways, always with the same bytes.) While it compiles, Lean reads nothing but the imported modules: the hand-written files `ZF9.*` with one point in their name, `FMXG.GridV3`, the files `LBHK.F09<tube>F` and `LBHK.F09<tube>K` of the tube, `FMXG.<tube>.Join` for a narrow strip of masses round a curve, `LBHCNT.F09.Wv4*` for the strips, and files of the same tube. On one processor a file with small boxes takes six minutes on average, the files `P` thirteen, `Rv` and `Rs` half an hour, with up to 8 GB of memory, a few of them more.
