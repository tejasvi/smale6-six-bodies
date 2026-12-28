# Leaves of a chart near a pole

This folder writes 15,323 Lean files with 151,023 theorems: all modules `PoleY.<pack>.<side><sheet>.M<number>`. They are used by the families `XSLPole` and `XSLEscR`, below the module `D3ASM1.LastThmR23` (input 33). Every file comes out byte for byte.

## What a file says

Up to ten boxes `L0` to `L9` of the three parameters of a chart around a pole (ten in 14,876 of the files). A box has six lines of numbers and one theorem:

* `pcs`, `hs`: middle and half widths of the box, unit 2^-40;
* `zN`: ten polynomials of degree 6 in the three parameters, which follow a solution of ten equations over the box; all coefficients packed into one natural number;
* `yN`: a linear approximation of the inverse of the derivative, packed in the same way;
* `rds`, `ells`: ten radii and ten smaller bounds, unit 2^-40;
* `ok`: the checking program `FGCE2.H2.f4HcheckProgLeaf` answers `true` on these numbers. The kernel runs it (`decide +kernel`); the only axiom is `propext`.

13,934 files `PoleY.<pack>.P<sheet>.M<number>` belong to the upper side of the chart and import `PoleY.ProgP`, 1,389 files `PoleY.<pack>.N<sheet>.M<number>` to the lower side and import `PoleY.ProgN`. The four digits of a sheet are its label; the pack (`R1`, `J9`, `G`, ..) only tells in which round a file was written.

## How the texts are written

1. `data/leaves.zip` has one member for each sheet of a pack. It holds for each box the middle and half widths, a start value of the solution with twelve binary places, and the radii.
2. `program/chart_numbers.cpp` solves the ten equations (`data/charts.txt`: the 132 steps of `PoleY.ProgP` and `PoleY.ProgN`) with Newton's method at the 7 x 7 x 7 Chebyshev points of the box. The polynomials are the least-squares fits over these points, rounded to 28 or fewer binary places, the inverse to 22. All operations are plain double operations in a fixed order, and no mathematical library is called, so every machine gives the same numbers.
3. The numbers in the proof were once computed in the same way by another program. The rounding is so coarse that the two agree everywhere but in 51 places among 375 million; these places stand in the table. So the file comes out byte for byte.
4. `program/leaf_texts.py` packs the numbers and prints the file.

Nothing about the search has to be trusted: the theorem says only that the exact test passes.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`. It needs Python 3.9 or later (nothing beside its own library) and a C++17 compiler; `chart_numbers` is compiled once into `OUT/.build`. For many files:

```
c++ -O3 -std=c++17 -ffp-contract=off -o /some/place/chart_numbers program/chart_numbers.cpp
export CHART_NUMBERS=/some/place/chart_numbers
python3 program/write.py --all OUT 8             # all files, 8 at a time
python3 program/write.py --sums LIST 8           # LIST: module TAB SHA-256; compares, writes nothing
```

A file takes a quarter of a second, all together less than an hour on one processor. All 15,323 files (2.4 GB) were written once in this way and compared with the list of the Lean sources: every SHA-256 is the same.

## What Lean reads while it compiles such a file

Nothing but the imported modules `FGCE2.H.OpsV2` and `PoleY.ProgP` or `PoleY.ProgN`. A file needs 15 to 55 seconds and about 2 GB of memory. Command line option: `--threads=1`.

## Heads

The stored head of a file names its maker and the program that wrote it, nothing else.
