# End pieces near the escape surface: as texts

63,678 modules of the package `B4ER1`, used in input 33 by the joins of the end pieces (`R1EW1`). `texts.list` has all names; `MAP.tsv` says for each kind of file what it states. The texts go out as they are, in place of a program. Six more modules of the package stand in the common library and are not listed here.

## What they are

Most of these files end in a statement `EndOK M T` (defined in `P1B4H1.EndCover`): there is one number R such that for all masses in the set M every zero u of the ten equations, whose first four unknowns are comparable (ratio at most 16), has these four all of size at most R or lies, together with its masses, in the tube set T. So solutions can run off in this way only inside T.

This is reduced to five smaller questions. The census of a class (a, b) at the masses m (`ClassCensus`, in `P1CN.B4.Classes`) says: every y in C^4, not zero, that solves the leading equations `y_i^2 = linZ m (zN a b) y i` and has comparable entries (`|y_j|^3` at most `16 |y_i|^3`), has `g = y_0^3 + m_0 y_1^3 + m_1 y_2^3 + m_2 y_3^3` different from zero. The five classes are (1,1), (1,w), (w,1), (w,w) and (w,w^2), with w a cube root of unity. Where all five hold over a compact set of positive masses, `EndOK` holds there with the empty tube set (`P1B4H1.endOK_of_census`).

The class (1,1) has solutions with `g = 0` over a surface in the space of the masses, called the escape surface here; there tubes are needed.

- `EPU`: pieces with the empty tube set. In 20,723 files one root module has the five censuses over a whole root cell. In 17,451 a test in integers on each layer (`B4ER1.FC11`) settles the class (1,1), in 1,347 a certificate for each layer (`EPU.._L`).
- `EPU.S..`, with `ESCP` and `EPS`: boxes of masses near the surface. `ESCP` names the cells of the surface in which the solutions with `g = 0` lie, and these cells are the tube set; for about half of the boxes there is none, and the tube set is empty.
- `EPX`, `S0L`, `EPH`, `GAP`: pieces across the surface, cut into layers; the thin layer in the middle has leaf tubes, the outer ones have the empty tube set.
- `ARC` and `RL`: parts of root cells in which the class (w,w) or (w,1) has solutions with `g = 0` along a curve in the space of the masses. `RL` shows that a part has none; near the curve the cells along it are tubes too.

Their numbers are integers (centres, radii, coefficients of linear combinations, masses times a power of two); Lean's kernel computes the tests (`by decide +kernel`).

They were written by some twenty small programs, out of boxes and certificates that a search had found. The files of the last four lines of the map are nearly all written by hand.

## Size

1.72 GB plain and 0.27 GB packed together (sorted by kind and name, `zstd -19 --long=27`): 27 KB plain and 4.3 KB packed a file.

## Compiling

Lean 4.35.0. The options stand in `MAP.tsv`: `ARC.P`, `ARC.L` and `RL` were compiled without `-DElab.async=false`, the others with it. A file takes some 9 seconds on the average.

The files read nothing but the modules that they import. The lines `#print axioms` at their end print the axioms that a theorem rests on: at most propext, Classical.choice and Quot.sound.

464 of the compiled files hold a warning of a linter and with it the path of the text (field 5 of the map says `warning stored`); they get another SHA-256 in every other folder. 461 of them are the files of `names/layers-by-certificates-one-layer.zst`: they say `fin_cases i <;> ..` for a list of layers that has one member only.

## Neutral head

In 25 texts one line of the first comment (`/-! .. -/`) has lost some words that told who had asked for the file; the number of lines is the same and nothing else is changed. `names/neutral-heads.tsv` has them: module, SHA-256 in the list of the Lean sources, SHA-256 of the text as it goes out. Their compiled files differ from ours in this comment.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 63,678 files 48,797 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
