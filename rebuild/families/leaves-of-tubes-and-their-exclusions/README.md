# Leaves of tubes and their exclusions

This folder writes 75,238 Lean files: all modules whose names begin with `K1OL.`. They are used in the inputs 24 to 27, below the module `RCCOV1P.UK.FinalV1`, by the families `K1oRec..` and `K<number>M<number>..`. Every file comes out byte for byte.

## What the files say

Over a box of three real parameters a system of polynomial equations is solved by certain curves of points. A **tube** is a list of polynomials that follow one solution over the box, with a radius for each unknown.

| files | number | content |
|---|---|---|
| `K1OL.<family>.<kind>L<number>` | 37,046 | eight tubes (in 205 files four), 295,548 together |
| `K1OL.<family>.<kind>D<number>` | 36,618 | the exclusions for the tubes of the `L` file with the same number, 292,124 together |
| `K1OL.<family>.<kind>Kinds` | 398 | the equations of the kind and their derivatives as short programs; theorem `KT_ok`: both are well formed, and the second is the derivative of the first |
| `K1OL.<family>.<kind>DKinds` | 1,176 | the expressions that the files `D` test, as short programs; theorems `KPd_wf`, `YP_wf` |

A record of an `L` file has one box (`CS<i>`, `HS<i>`: middle and half widths, unit 2^-60) and one tube `R<i>`: the polynomials, the radii, an approximate inverse of the derivative and some lower bounds, all as natural numbers. Theorem `b<i>`: the box test `boxB` answers `true`: one middle and one positive half width for each parameter. Theorem `c<i>`: the tube test `tubeBTD` answers `true`; by a theorem of the library (`tubeBTD_sound_c`) there is then exactly one solution in the tube for every point of the box, and the listed bounds hold there.

A record of a `D` file belongs to the tube `R<i>` of the `L` file that it imports. `RD<i>` holds lower bounds for the expressions of `DKinds` and enclosures of the key values. Theorem `d<i>`: the exclusion test `killBTD` answers `true`: the conditions listed in `RD<i>` hold on the whole tube, namely the first expressions stay away from zero (lower bounds) and the real parts of one or more further ones are negative. Theorem `y<i>`: the test `keyBT` answers `true`: the key values, by which two solutions of one box are told apart, lie in the enclosures.

The kernel runs all tests (`decide +kernel`). 797 of the `L` files also hold a theorem `ck_K`, which compares the program of the kind with a stored copy, and import one module `QXC1.CK..` for it.

## How the texts are written

1. `data/leaves.zip` holds for each tube its name, its label, its box, a start value with twelve binary places, the radii and the lower bounds.
2. `program/ptm_numbers.cpp` solves the equations at N x N x N points around the middle of the box (N = 12, 16 or 20), first in double, then once in double-double, and takes Fourier sums over these points: they are the coefficients of the polynomials. The inverse of the derivative is treated in the same way. All operations stand in a fixed order and no mathematical library is called, so every machine gives the same whole numbers. The equations are read out of the `Kinds` file.
3. The numbers in the proof were once searched in floating point. Three in a hundred of them differ from the computed ones in the last kept place. These differences stand in the table too. So the file comes out byte for byte.
4. For a `D` file `program/write_light.py` evaluates the expressions of `DKinds` on the tube in exact whole numbers (`program/exact_*.py`) and prints the bounds.
5. The files `Kinds` and `DKinds` stand in `data/kinds.json.xz` as they are; 365 of the 1,574 are different apart from the name of the module.

Nothing about the search has to be trusted: the theorems say only that the exact tests pass.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`. It needs Python 3.9 or later (nothing beside its own library) and a C++17 compiler; `ptm_numbers` is compiled once into `OUT/.build`. For many files:

```
c++ -O3 -std=c++17 -ffp-contract=off -o /some/place/ptm_numbers program/ptm_numbers.cpp
export PTM_NUMBERS=/some/place/ptm_numbers
python3 program/write.py --all OUT 16            # all files, 16 at a time
python3 program/write.py --sums LIST 16          # LIST: module TAB SHA-256; compares, writes nothing
```

One `L` file takes two to fifteen seconds on one processor, a `D` file one second more; all together some 40 processor-hours. All 75,238 files (27.7 GB) were written once in this way and compared with the list of the Lean sources: every SHA-256 is the same.

The tables take 113 MB. `data/leaves.zip` has one member for up to 48 leaves of one kind, packed inside (LZMA, seven bits a byte), so a second packing gains nothing.

## What Lean reads while it compiles such a file

Nothing but the imported modules. An `L` file imports `PTMCore1.LeafCoreV2`, `PTMCore1.LayV1`, `PTMCore1.PinsCoreV4`, `PTMCore1.GeDirCoreV1` (library) and the `Kinds` file of its kind; a `D` file imports its `L` file and `DKinds`. Command line options: `--threads=1 -DElab.async=false`.

## Heads

The stored head of a file names its maker, the program that wrote it at the time and the table of formulas it used, nothing else.
