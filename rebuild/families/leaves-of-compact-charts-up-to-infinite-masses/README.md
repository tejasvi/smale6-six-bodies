# Leaves of compact charts up to infinite masses

This folder writes 7,944 Lean files with 242,978 theorems: all modules named in this table. Trees of boxes import them, and above these stand the assembled sheets of input 33 (by way of `D3ASM1.LastThmR23`). Every file comes out byte for byte but for one bracket in the head of 6,749 of them (see the end of this page). The library files, trees and sheets of the five packages are not written here; they are among the texts.

| modules | files | leaves | chart | second theorem of a leaf | imported by |
|---|---|---|---|---|---|
| `HPS1G.<zero>.A<number>` | 6,347 | 99,794 | types `A`, `D`, `E`, `F`, `G` (`HPS1G.TypesV1`) | `holdG` | `HPS1G.<zero>.T<number>` |
| `HPS1T.<sheet>.A<number>` | 269 | 4,188 | `HPS1T.progT` | `holdTB` | `HPS1T.<sheet>.T<number>` |
| `HPS1S.<sheet>.A<number>` | 133 | 1,999 | `HPS1S.progE` | `holdB` | `HPS1S.<sheet>.T<number>` |
| `HPS1EDG.<zero>.A<number>` | 50 | 715 | `HPS1EDG.progEdge` | `holdE` | `HPS1G.<zero>.E<number>` |
| `CKill1.<zero>.A<number>` | 1,145 | 14,793 | types `A`, `D`, `G` and the types `W01`, `W04` to `W07` of `C42DT` | `CKill1.symTB`, or one of two or three tests | `CKill1.<zero>.T<number>` |

## What a file says

A file belongs to one zero (or sheet, 258 in all) and holds up to 16 leaves. A chart has three parameters and ten complex unknowns. The parameters are made of the ratios of the masses; for a parameter 0 a ratio is infinite, and the boxes reach up to this value, so finitely many of them cover all masses. A leaf is a box of the three parameters with

* its middle and half widths, unit 2^-40, written in the statements;
* `z<n>`: ten polynomials of degree 6 in the three parameters, which follow a solution of the ten equations of the chart over the box; all coefficients packed into one natural number;
* `y<n>`: a linear approximation of the inverse of the derivative, packed in the same way;
* ten radii and ten smaller bounds, unit 2^-40, written in the statements.

The theorems of a leaf:

* `c<n>`: the test `checkProgLeaf` answers `true`. Over each point of the box there is then exactly one solution of the ten equations within the radii around the polynomials, and it lies within the smaller bounds (`HPS1G.pieceT`, `HPS1T.pieceT`, `HPS1S.pieceX` and their like);
* `h<n>` in the first four packages: a second test answers `true`. By its soundness theorem (`HPS1G.hold_soundG`, `HPS1T.hold_soundT`, `HPS1S.hold_sound`) the inequality `TriHoldQ` (the number `EtilU` lies in the triangle with inradius `StilU`) then holds at every zero of the equations of the problem in this tube; `holdE` is this test together with one for the wall of the edge chart;
* `h<n>` in `CKill1`, zeros marked `kill Rim` in the head (3,222 leaves): the polynomials are symmetric under conjugation (`CKill1.symTB`), so the one zero over each mass is its own conjugate;
* `h<n>` in `CKill1`, zeros marked `kill E` (11,571 leaves): one of two or three tests answers `true`, the test of the triangle in one or two forms or `CKill1.enG`, which allows another inequality at each of three rotations. The table says which of them holds.

The kernel runs all tests (`decide +kernel`); `c<n>` goes by way of a faster form of the test, `FGCE2.HD2.checkProgLeaf_of_fast4H`.

## How the texts are written

1. `data/leaves.zip` has one member for each zero. It holds for each leaf the middle and half widths of the box, a start value of the solution with twelve binary places, the radii and the smaller bounds. The form is described at the head of `program/leaves.py`.
2. `program/chart_numbers.cpp` solves the ten equations (`data/charts.txt`: the steps of the thirteen programs named in the table, one line each) with Newton's method at the 7 x 7 x 7 Chebyshev points of the box. The polynomials are the least-squares fits over these points, rounded to 26 binary places, the inverse to 14. All operations are plain double operations in a fixed order, and no mathematical library is called, so every machine gives the same numbers.
3. The numbers in the proof were once computed in the same way by another program. The rounding is so coarse that the two agree everywhere but in 10 places among 301 million; these places stand in the table. So the file comes out byte for byte.
4. `program/leaves.py` packs the numbers and prints the file.

Nothing about the search has to be trusted: the theorems say only that the exact tests pass. The folder `leaves-of-a-chart-by-difference-types` writes the leaves of `C42DT` with the same program for the numbers.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`, `bash make.sh all OUT 8` writes all files with 8 processes, and `bash make.sh all - 8` writes nothing and compares every text with `data/sums.tsv.xz` (module and SHA-256 of the texts as they are written here). It needs Python 3.8 or later (nothing beside its own library) and a C++17 compiler; `chart_numbers` is compiled once into `build`.

`bash make_many.sh NAMES OUT 8` writes the texts of all modules that stand in the file NAMES, one a line, with 8 processes.

A file takes a tenth to a quarter of a second, all files together a quarter to half an hour on one processor. All 7,944 files (1.9 GB) were written once in this way, with a program compiled for any x86-64 processor, on an Intel processor, and once more on an AMD one: every SHA-256 is the one in `data/sums.tsv.xz`.

## What Lean reads while it compiles such a file

Nothing but the imported modules `FGCE2.H.RelDecV2` and the definitions of the chart and its tests, named in the first lines of the file.

## Heads

The stored head of a file names its maker, a day or the program that wrote it first. In 6,749 of the files (all of `HPS1G`, `HPS1T` and `HPS1S`) that were compiled for the proof this head had one bracket more, with the place of the run that made the numbers. It was taken out, so these texts have a neutral head, and nothing else was changed: each of the originals was read, had the sum in the list of the Lean sources, and is the text written here once the bracket is taken out. `CHANGED.tsv` has for each of these modules the sum in the list and the sum of the text as it is written here. Lean stores such a head in the compiled file; no definition and no theorem depends on it. The 1,195 files of `HPS1EDG` and `CKill1` are as in the list.
