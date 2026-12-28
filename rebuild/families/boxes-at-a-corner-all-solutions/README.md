# Boxes at a corner, all solutions

This folder writes 21,614 Lean files: all modules whose names begin with `TTRG2.BandX.`, `TTRG2.FarX.`, `TTRG2.LowX.`, `TTRG2.N108X.`, `TTREBox.`, `TTRLowBox.` or `TTRN108.`, and the boxes `TTRInfBox.F<number>`. They belong to input 6; the modules `TTRG2.Band3S..`, `TTRG2.Slab6XV1`, `TTRG2.FarS3..`, `TTRG2.CovLow..`, `TTRG2.Up108..`, `TTREHorn.Slab..`, `TTRInfBox.FarStripV1`, `TTRInfTop.N..` and `TTRLowTop.Cov..` put the boxes together.

## What the files say

Near the corner `a2 = 1` of the chart of the parameter `a2` the paper uses the real numbers `t > 0` and `g` with

    a2 = 1 - t^4 + i g t^2.

At a point `(t, g)` the equations of the problem lead to 120 solutions `(s, v, u12, u13, u23)`: `s` is a root of a polynomial of degree 120, the other numbers follow from it. Each box is a rectangle of parameters. For each solution the files hold a tube over the whole box: polynomials of degree 6 in the two parameters and a radius, so that exactly one solution lies in the tube at every point of the box (a test of Krawczyk's kind). The kernel computes the test again in whole numbers with 128 binary digits behind the point.

| package | boxes | files of a box | the theorem of a box |
|---|---|---|---|
| `BandX` | 784 | 16 | `box_ok`: **no corner point with `(t, g)` in the box satisfies the hypotheses** (`TTRMass`, `TTRHypNKB`). All 120 solutions are enclosed, they are different from each other, and for each of them a quantity that would have to be real and of a certain sign at a true point has another argument |
| `TTREBox` | 291 | 16 | the same as `BandX`, for `t` from 0 to 3/16; here `t = 0` is the edge of some boxes |
| `N108X` | 24 | 21 | `all_ok`: the same tests for the 108 solutions other than the families `L2` and `L2d`; `TTRG2.Up108..` puts them together with the twelve others |
| `TTRN108` | 14 | 21 | the same as `N108X`, at the upper edge; `TTRInfTop.N..` puts them together with the twelve others |
| `FarX` | 241 | 5 | `rect_ok`: these other twelve solutions, which go to infinity at `t = 0`, `g^2 = 2`: at every corner point over the box there are twelve different ones, all with `|s| > 3/2`, and none belongs to a true point (`FarAt p a2 a3 t (3/2)`). The parameters are `p` and `la` with `t^2 = la p^3`, `g^2 = 2 - (1 - la) p^3` |
| `TTRInfBox` | 57 | 5 | the same as `FarX`, on the strip at the upper edge |
| `LowX` | 114 | 26 or 8 | `rect_ok`: 72 solutions (chart `A`) or 18 solutions (charts `tt`, `st`, `tr`) near the lower edge, pairwise different, each in a named region and none of them true (`Fam`) |
| `TTRLowBox` | 64 | 26 or 8 | the same as `LowX`, further along the lower edge |

Files of a box: `Data`, `D<j>` or `Bp` hold numbers only, `P<j>` one kernel test for each solution, `Base` and `Pairs` the tests on the quantities that depend on the parameters only and on pairs of solutions, `Final`, `All` or the name without a suffix the theorem.

## How to call it

    bash make.sh TTRG2.BandX.BoxX10u640w1P00V1 OUT     one file; all files of its box are written with it
    bash make.sh --all OUT                             all 1,589 boxes, one process a box: 5.2 GB, some 85 processor hours
    bash make.sh --boxes                               the boxes with their numbers

A box of `BandX`, `TTREBox`, `N108X` or `TTRN108` takes two to five minutes, one of `FarX`, `TTRInfBox` or of the small charts of `LowX` and `TTRLowBox` half a minute, chart `A` two and a half minutes.

It needs Python 3.12 or later with the packages `mpmath` 1.3.0 and `python-flint` (0.9.0 was used: `pip install mpmath==1.3.0 python-flint==0.9.0`), and it reads nothing outside this folder.

## How it works

`program/write_box.py` reads the box out of the name (`data/numbers.tsv` for `LowX`, `TTRLowBox`, `TTREBox` and `TTRInfBox`). `centre_roots.py` finds the 120 solutions at the centre: values of the polynomial on the unit circle, its coefficients by a Fourier sum, its roots by python-flint. `band.py`, `far.py` and `low.py` follow each solution to 81 points of the box, put polynomials through them and find the radius; `end_kit.py`, `tk_mirror.py`, `tra1_mirror.py` and `tra2_mirror.py` compute with the same whole numbers as the Lean files. `texts.py` writes the files. Tests that only say yes or no (that solutions differ, that other branches are no solutions) are left to Lean.

## Same bytes

All 21,614 files were written with this folder and compared with the published SHA-256 sums: every one is the same (2026-12-27, Python 3.14.4, 84 processor hours in all). 24 boxes of all kinds were written again on a plain Debian 13 with Python 3.13.5: the same.

The numbers come from whole numbers and from `mpmath`, which computes in software; the kind of processor does not matter. The order of the solutions is the order in which python-flint gives the roots; another version could give another order, and then the same tubes would stand in other places. In a few boxes at `t = 0` two pairs of solutions lie so near to each other that their order was another one when the files were made; `data/order.tsv` names the places to exchange.

## Heads

The first comment of a file names the programs that wrote it and, in one short word each, their makers. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean -j1 --threads=1 -DElab.async=false -o X.olean X.lean

with the imported files on `LEAN_PATH`. Lean reads nothing but the imported files and starts no other program.
