# Solutions beside the fourth curve

This folder writes 132,483 Lean files: all files `SPH.Q..`, `SPG.Q..`, `SPG.H..` and `GCHV.Q..`. They are used in input 3, below the theorem of the module `CoreTopFinalV41`.

## What the files say

A **cell** `i2_i3_j` is a box in three real numbers: `exp(i2/25) <= rho2 <= exp((i2+1)/25)`, the same for `rho3` with `i3`, and `j/32 <= s <= (j+1)/32`. Seven polynomial equations in seven complex unknowns belong to every place of a cell. Near the curve `s = 1`, `(rho3 - rho2)^2 (rho2 + rho3) = 1` (the fourth curve), and more generally where `x2` and `x3` come close to each other, the usual form of the equations is singular. These files use other unknowns, in which the solutions stay regular, and enclose the solutions of one branch, 84 ordinary and 36 special ones, box by box. The boxes together cover the cell, except for small regions that other files treat; that they do is proved in other files too, not here.

Some of the unknowns are scaled with a number `q`, a square root of `x2 - x3`. It is a fourth parameter of the equations: the theorems hold for every complex `q` whose real and imaginary part are at most a bound `qe / 2^64` that belongs to the box.

| files | number | content |
|---|---|---|
| `GCHV.Q<cell>_<n>` | 22,039 | the 84 ordinary solutions of a cell, up to six certificates in a file. A certificate is a box, a centre, an inverse, radii, and the check that the interval test of Newton's method holds (`r.._ok`, by `decide +kernel`). Theorem `r.._tube` (`GCHS.TubeW`): at every real place of the box and for every such `q` the seven equations have a solution whose seven numbers lie in the given rectangles |
| `SPH.Q<cell>_z<label>` | 51,718 | the 36 special solutions beside `x2 = x3`, one label a file (in parts `_p0`, `_p1`, .. of at most 40 boxes). On every box the same theorem (`b.._tube`), and `b.._kraw` (`GCH.KrawConclB`): there is exactly one solution in the tube around the centre |
| `SPG.Q<cell>_z<label>` | 57,129 | the same special solutions as roots `a2` of one equation. On every box: the equation has a root in a given rectangle, with `x2 - x3` in another one (`g.._tube`, `SPG.TubeG`); `x2 - x3` is so small that its square roots keep the bound for `q` (`g.._ball` or `g.._ball2`; on boxes away from `x2 = x3` instead `g.._rq`: one of its two square roots lies in a given square); the rectangle lies in the common one of the cell (`g.._H`); and the numbers of the solution lie in the rectangles of a record (`hrec..`) |
| `SPG.H<cell>` | 1,597 | the common rectangle `H`, and theorem `uniq`: at every place of the cell the equation for `a2` has at most one root in it |

Some files are in the plain form, where Lean computes centre and inverse itself (`newton`); others are in the dense form, where both are written out as digits, which makes the check about twice as fast. `data/` says which form a file has.

## How to call it

```
bash make.sh SPH.Q54_55_17_z0 OUT       # one file
bash make.sh --cell 54_55_17 OUT        # all files of one cell
bash make.sh --list                     # the names of all files
```

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

Python 3.11 or later with its standard library is enough (tried with 3.13 and 3.14). About half a minute for each box of a file: 88 percent of the files have one to six boxes, the largest `SPH` file has 40, the largest `SPG.Q` file 274. With the package `python-flint` the same numbers come out five times as fast. All files together take about 105 processor-hours with a compiled version of the two products in `tm.py`; it gives the same numbers, is not needed and not part of this folder.

## Where the numbers come from

Nothing of a certificate is stored. The program computes it anew:

1. The solution is followed in double precision from a start to the box: the special solutions from closed formulas for their start values (`special.py`, `start`), the ordinary ones from their values at the centre of one of 13 source cells (`data/roots.tsv`), along the curve. This only decides which solution is meant. At the centre of the box it is computed to 60 digits (`follow.py`, `polish`).
2. Centre and inverse are rounded to units of 2^-64. From there on everything is arithmetic with integers: the same operations as in Lean's check (`tm.py`, `core.py`, `cert.py`). The radii are found by iteration from 1.
3. The box is widened a little, so that neighbours overlap, and the test is repeated; then the rectangles are read off.

The tables hold only what a search decided:

| table | content |
|---|---|
| `special.tsv` | how each cell was cut for each special solution, as a word of a few signs (explained at the beginning of `special.py`) |
| `ordinary.tsv` | which solutions and boxes stand in which file |
| `roots.tsv` | the 84 solutions at the centre of 13 source cells, 17 digits |
| `cells.tsv` | for every cell the labels and the form of its files |
| `hulls.tsv` | the common rectangle of every cell; it is the hull of the rectangles of `a2` in the files `SPG.Q` and of the branch rectangle, 2^56 units wider (in two cells the hull of a part of them; the others lie inside it) |
| `grid.tsv` | the integers with which the ends of the cells stand in the Lean text of the count |

A wrong table cannot give a wrong theorem: Lean checks every certificate again.

## Same bytes

All 132,483 files were written with this program and compared with the published list of the SHA-256 sums of the Lean texts: all 132,483 are the same. After that run the absolute value of a complex number was moved into a file of its own (`program/library_hypot.py`) and the square root was written as the textbook formula. Both are used only for the small certificates in the files `SPG`: all their 278,368 start values and roots came out the same, bit for bit, and 814 of these files, from 81 cells, were written once more with the changed program: the same bytes.

What is printed does not depend on the version of Python, on the processor or on the mathematical library of the machine: it comes from whole numbers, from Python's module `decimal`, or, in the small certificates of `pieces.py`, from single real steps in double precision. One of these steps is a product and a sum with a single rounding. The C library behind the first writer found the absolute value of a complex number in this way; other versions of that library do it in another way, and then about one square root in twenty-five has another last digit. The program writes the step out, so it needs no particular library: it stands alone in `program/library_hypot.py`, after the source of the GNU C Library, with its notice and under its licence (LGPL-2.1-or-later).

The first comment of every file names the program that wrote it first, and its maker or the maker of a list, by short names without another meaning. They stand in the program too, in the lines that print this comment. They stay because Lean keeps this comment inside the compiled file.

## Compiling

`lean -j 1 -DElab.async=false -Dlinter.all=false`, Lean 4.35.0. A file reads nothing but its imports: the arithmetic (`MixTMKitLok192V1` and what is below it), the lists of equations (`GCHS.ProgsV1`, `GCHS.ProgsABV1`, `SP36.ProgsV1`, `SPF.ProgsV1`), `SPG.UniqV1`, `SPG.NumFV1`, `SPG.Ball2V1`, and for the dense form `CVF1.LCB.DenseV5`, `FastEV1`, `FastBV1`. Every file `SPG.Q..` imports the file `SPG.H..` of its cell. A file `GCHV` took 5 to 100 seconds (46 on the average) and up to 4.4 GB of memory, a file `SPG.Q` in the dense form some ten seconds; for `SPH` the time grows with the number of boxes.
