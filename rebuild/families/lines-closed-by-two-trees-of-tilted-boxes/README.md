# Lines closed by two trees of tilted boxes

One program writes all 10,284 Lean texts of the package `Q2SM` of input 3, about 5.2 GB, and they come out byte for byte: every text is compared with its published SHA-256 before it is written. The tables hold only the numbers of the lines, 1.7 MB; the trees are searched again.

## What the texts say

A *line* is a box of three real parameters, `sigma`, `rho2 - rho3` and `rho2 (1 - tau)` with `sigma^3 rho2 = 1`, and six complex quantities, each within given radii (real and imaginary part) of an affine function on the box. The box may begin at `sigma = 0`. `GSet cls L` is the set of the blocks that fulfil the equations `MixRows` at a point of the box, with `1/a2`, `d25/sigma`, `d35/d25`, `d12/d25`, `d23/d25`, `d13/d25` in these ranges. `GSetT cls L` is the same with `1/a2`, `t`, `d35/sigma`, `d12 t/d25`, `d23/d25`, `d13/d35`, where `t^3 = d25/sigma`.

* **Data** (3,791 modules, `D` and `DT`): the 66 numbers of a line.
* **Closing modules** (3,791, `C` and `CT`): the theorem `kw` says `RTHD1.InKW p (GSet cls L)`, in `CT` with `GSetT`: the set and its sign partner lie in `HDFIN.KW p`, the set of the blocks at which every end of the class `p` with `r_K` in [1/20, 1] is excluded. It has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that.
* **Parts** (2,678, `PT`): the trees of 58 long lines, cut into modules of .5 to 1 million letters, and a head for each line.
* **Kit** (24 modules, stored whole in `data/texts`): the sets, the equations in three systems of coordinates, and the theorems by which a tree that passes its test closes a line.

Lean's kernel checks two trees for a line, one for the line and one for its sign partner. A tree covers the box of the parameters. A node cuts its box, takes other coordinates (a tilted box), makes the box narrower by a bound that follows from a formula for a mass, or ends with a rule that excludes it: the mass is not real, the size rule, or directions for six labels. For 7 long lines the ranges of one to three of the six quantities are cut first, and every piece has a tree of its own; for 7 others the labels may also use a second formula for one coefficient.

## How it is called

    bash make.sh Q2SM.C.T0V1M640_c9 OUT        writes OUT/Q2SM/C/T0V1M640_c9.lean
    bash make.sh all OUT 16                    all texts, 16 searches side by side
    python3 program/print_texts.py names       all modules: SHA-256 and the seconds of the search

It needs `python3` (3.9 or newer, no further packages), and for the closing modules and parts `gcc` and `g++` on an x86-64 processor with AVX2 and fused multiply-add (since about 2013). The first call assembles the three search programs in a second or two. A closing module takes from less than a second to some minutes on one processor; all together take about 29 hours. A part of a long line needs the search of the whole line; the call then writes all its parts, and a later call finds them.

## Why the trees come out the same

The search decides with double precision numbers, and one other last digit can lead to another tree. So the folder fixes the digits:

* `program/search/search_a.s.xz`, `_b`, `_c` are what the compiler of the first run made of `search_a.cpp`, `_b`, `_c`: g++ 15.2.0 with `-S -O3 -march=x86-64-v3 -std=c++20 -fno-math-errno -fno-trapping-math -fopenmp -DNDR=384` (a) and `-S -O2 -march=x86-64-v3 -std=c++17 -include array -include memory -fopenmp` (b, c). `make.sh` assembles these texts; so the reader's g++ may be another version. The three programs are editions of one search; the later ones know more charts, one more formula for a mass, another formula for a coefficient, and more ways to cut the ranges of the six quantities.
* `program/search/fixed_digits.c` holds the functions of the C library and of the compiler's library whose last digits changed between versions: `hypot`, `cabs`, `csqrt`, product and quotient of complex numbers, `exp2`, `cbrt`.

With both, Debian 13 (g++ 14.2, glibc 2.41) gives the published texts on AMD and on Intel processors. If other digits come out all the same, the program says so, writes nothing and ends with code 3.

## The tables

* `data/lines.tsv.xz`: one row a line: kind of the data module, name, class, form of the closing module, which search for the line and for its partner (see `SEARCH` in `program/print_texts.py`), size of the parts, the letter that some long lines carry in the names of their parts, seconds, the 66 numbers (box, then six quantities with eight coefficients and two radii each, times 2^64).
* `data/second_records.tsv.xz`: for the 108 lines closed in other coordinates, 41 numbers more; `inclusion` in `program/closers.py` computes from them, in whole numbers, the new line and the check that it holds the old one. For the 7 lines with cut ranges, the 66 numbers of a wider line with the same functions, which is closed in place of the line.
* `data/charts`: the equations of the charts as lists of steps. `data/sums.tsv.xz`: the SHA-256 of all texts.

`program/closers.py` writes the Lean text of a tree in whole-number arithmetic. The folder reads nothing outside of itself (`INPUTS.tsv`: none).

## Foreign code

`program/search/exp2_arm.c` follows Arm's Optimized Routines (MIT licence), `program/search/cube_root_glibc.c` the GNU C Library (LGPL-2.1-or-later); their notices stand at the head of the files. Everything else was written for this proof.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The texts were compiled with `--threads=1 -DElab.async=false`; Lean reads nothing but the imported modules while it compiles them.
