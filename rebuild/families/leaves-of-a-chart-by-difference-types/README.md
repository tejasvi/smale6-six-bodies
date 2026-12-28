# Leaves of a chart, by difference types

This folder writes 9,089 Lean files with 317,250 theorems: all modules `C42DT.<zero>.A<number>`. The trees `C42DT.<zero>.T<number>` and `C42DT.<zero>.B<number>.T<number>` import them, above these stand the tops `C42DT.<zero>.Top`, `C42DT.<zero>.B<number>.Top` and the records `S<number>BRP` (input 33, by way of `D3ASM1.LastThmR23`). Every file comes out byte for byte but for one bracket in its head (see the end of this page). The library files `C42DT.*V<number>`, `C42DT.Dat*` and `C42DT.Ty*`, the trees and the tops are not written here; they are among the texts.

## What a file says

A file belongs to one zero (171 zeros) and to one of fourteen types of charts, and holds up to 16 leaves (16 in 8,924 of the files). A chart has three parameters and ten complex unknowns; its type says by which powers of the parameters the unknowns are scaled and which of them are taken as differences from another one; in the types `T1`, `T2`, `T3` some are nonlinear functions of the unknowns of the problem. A leaf is a box of the three parameters with

* its middle and half widths, unit 2^-40, written in the statements;
* `z<n>`: ten polynomials of degree 6 in the three parameters, which follow a solution of the ten equations of the chart over the box; all coefficients packed into one natural number;
* `y<n>`: a linear approximation of the inverse of the derivative, packed in the same way;
* ten radii and ten smaller bounds, unit 2^-40, written in the statements.

The theorems of a leaf:

* `c<n>`: the test `checkProgLeaf` answers `true`. By `C42DT.leaf_atD` (types `T1` to `T3`: `C42DT.NC.leaf_atN`) there is then, over each point of the box, exactly one solution of the ten equations within the radii around the polynomials, and it lies within the smaller bounds;
* `h<n>`: the test `C42DT.hold6`, `hold4` or `hold3` answers `true`. By its soundness theorem the inequality `TriHoldQ` (the number `EtilU` lies in the triangle with inradius `StilU`) then holds at every zero of the equations of the problem in this tube;
* `n<n>` (types `T1`, `T2`, `T3` only): the test `C42DT.NC.nzA` answers `true`: the unknown with the index 8 (`T2`: index 6; the ten are numbered from 0) does not vanish in the tube. There the way back to the unknowns of the problem is continuous.

The kernel runs all tests (`decide +kernel`); `c<n>` goes by way of a faster form of the test, `FGCE2.HD2.checkProgLeaf_of_fast4H`.

| type | files | second theorem | third theorem |
|---|---|---|---|
| `W01`, `W02`, `W04`, `W05`, `W06`, `W08`, part of `W07` | 5,499 | `hold6` | |
| `PA`, `PD`, `PE`, `W03`, part of `W07` | 1,721 | `hold4` | |
| part of `W07` | 24 | `hold3` | |
| `T1`, `T3` | 1,036 | `hold6` without critical forms | `nzA 8` |
| `T2` | 809 | `hold6` without critical forms | `nzA 6` |

## How the texts are written

1. `data/leaves.zip` has one member for each zero. It holds for each leaf the middle and half widths of the box, a start value of the solution with twelve binary places, the radii and the smaller bounds. The form is described at the head of `program/leaves.py`.
2. `program/chart_numbers.cpp` solves the ten equations (`data/charts.txt`: the steps of the programs `prog` of the types, one line each) with Newton's method at the 7 x 7 x 7 Chebyshev points of the box. The polynomials are the least-squares fits over these points, rounded to 26 binary places, the inverse to 14. All operations are plain double operations in a fixed order, and no mathematical library is called, so every machine gives the same numbers.
3. The numbers in the proof were once computed in the same way by another program. The rounding is so coarse that the two agree everywhere but in 21 places among 357 million; these places stand in the table. So the file comes out byte for byte.
4. `program/leaves.py` packs the numbers and prints the file.

Nothing about the search has to be trusted: the theorems say only that the exact tests pass.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`, `bash make.sh all OUT 8` writes all files with 8 processes, and `bash make.sh all - 8` writes nothing and compares every text with `data/sums.tsv.xz` (module and SHA-256 of the texts as they are written here). It needs Python 3.8 or later (nothing beside its own library) and a C++17 compiler; `chart_numbers` is compiled once into `build`.

`bash make_many.sh NAMES OUT 8` writes the texts of all modules that stand in the file NAMES, one a line, with 8 processes.

A file takes a quarter of a second, all files together forty minutes on one processor. All 9,089 files (2.3 GB) were written once in this way on an AMD processor, and once more with a program compiled for any x86-64 processor on an Intel one: every SHA-256 is the one in `data/sums.tsv.xz`.

## What Lean reads while it compiles such a file

Nothing but the imported modules `FGCE2.H.RelDecV2` and `C42DT.Dat<type>`, `C42DT.Dat4<type>` or `C42DT.Dat6<type>`.

## Heads

The stored head of a file names its maker and a day. In the files that were compiled for the proof this head had one bracket more, with the place of the run that made the numbers. It was taken out of all 9,089 texts, which so have a neutral head, and nothing else was changed: each of the 9,089 originals was read, had the sum in the list of the Lean sources, and is the text written here once the bracket is taken out. `CHANGED.tsv` has for each module the sum in the list and the sum of the text as it is written here. Lean stores such a head in the compiled file; no definition and no theorem depends on it.
