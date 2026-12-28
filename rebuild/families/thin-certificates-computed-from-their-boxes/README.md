# Thin certificates in one chart, computed from their boxes

This folder writes 73,368 Lean files, byte for byte: 15.8 GB of text out of tables of 2.2 MB. They are the package `RK1S9P`, and they stand below the theorem `HREST.LightMonoV1` (input 3).

## What the files say

A name `RK1S9P.E6F<n>WP7<X><i>` has three parts: `<n>` the family (a set of equations and signs, 72 of them), `<i>` the number of the file in it, and `<X>` one of three steps. The three files with the same `<n>` and `<i>` treat the same boxes, at most eight ("leaves"), each a small cell for one complex and one real coordinate of the chart, `sg` and `r13`.

| file | number | content |
|---|---|---|
| `C` | 24,456 | `cert<j> : encLeafQ P <box> <enclosures> = true`. A straight-line program `P` of some 2,165 steps is run over the box in whole numbers, with Taylor models of second order that keep a bound for all that they leave out. The 33 rectangles written in the file contain what comes out. Evaluated by the kernel (`decide +kernel`) |
| `O` | 24,456 | `L<j>` is the box as a condition on a point `c` of the chart, `b<j>` the rectangles. `out<j>`: a point in the box that satisfies the equations (`EFacts`) and signs (`ESigns`) of the family has its quantities in these rectangles |
| `K` | 24,456 | `d<j>` holds 37 rational bounds, `ok<j>` tests them against the rectangles (`S2OK8Q`, evaluated by the kernel). From this follows the certificate of the box, `leaf<j>`, and `fileCert` and `fileRep` say it for all boxes of the file together |

The certificate `ThinCertRep (fun c => L<j> c ∧ ESigns c) (1 / 2 ^ 10)` says: take a point `c` of the box that satisfies the equations (`GenFactsE2`) and signs of the chart and lies in its region (`RegED`) and in its thin set (`ThinE`: the quotients r13 = m1/m3 and r23 = m2/m3 are real, and r23 - 1 - r13 is smaller in absolute value than `|sg^2 xi3|^2`), with `|c.sg|^2` at most `1/2^10`, and positive numbers `lam` and `om` with `c.sg^3 * m1T c = om * m5T c` and `c.nu * (lam * m5T c) * c.sg^2 = 1`; then `PsiT c (lam * m5T c)` is not zero.

## How to call it

```
bash make.sh RK1S9P.E6F20WP7C195 OUT        # one file: OUT/RK1S9P/E6F20WP7C195.lean
bash make.sh --all OUT 16                   # all files, 16 processes
bash make.sh --names                        # the names of all files
bash make.sh --check SUMS.tsv 16            # writes nothing, compares SHA-256 sums (name TAB sum)
```

Plain Python 3 is enough, no numpy and no other package; nothing outside this folder is read. A box takes about an eighth of a second, a single file one to two seconds, and all files together some seven hours of one processor.

## The tables

* `data/families.tsv`: for each of the 72 families the number of its program, its set of boxes, and the sign of the coordinate `s` near which it lies.
* `data/steps.json.xz`: the 32 programs as lists of steps (constant, sum, difference, product, negative, conjugate, power, inverse, inverse of a square root), and which 33 registers are enclosed. The first eleven registers are the inputs.
* `data/leaves.tsv.xz`: the 24,438 boxes of the nine sets, one a line: the set; the cell of `sg` (centre and half width); the range of `r13`; the name of the file of the search that found it; 25 fields for the box itself, in units of 2^-64; and for each of the eight families of the set two exponents, the powers of two by which the program scales two of its quantities.

A box is not a product of intervals. It has nine noise symbols, each between -1 and 1: two for `sg`, one along the curve of solutions, five across it, one for `s`. The coordinates `tau`, `x2` and `y3` (six real numbers) are linear in them. In the table stand for each of the six its centre, its coefficient along the curve and its own half width (`-` for the one that runs along), then the three complex coefficients of `sg`, and the half width of `s`.

## What is computed

* `program/taylor.py` goes through the steps of a program as Lean's kernel does, with the same roundings, and gives the 33 rectangles.
* `program/bounds.py` takes the 37 bounds out of the rectangles in exact fractions, each rounded to a multiple of 2^-40 to the safe side. Two of them (`tC`, `tB`) are the first in a short list of trials for which all conditions of the test hold.
* `program/texts.py` holds the wording of the three files, `program/make.py` reads the tables and writes.

The boxes were searched: a program in floating point covers the region of each family with cells, and cuts a cell further where the test fails. That search is not needed here and is not part of this folder. Lean checks every box, and that the boxes fill the region.

## The same bytes on every machine

All numbers of the texts are whole numbers or exact fractions, rounded in a fixed way. In the texts a coefficient stands with 2^512 added, so that it is a natural number. The one step in floating point is the first guess of a square root in `bounds.py`; the root of a double number is rounded in one way only, so every processor gives the same.

**Checked.** All 73,368 files were computed out of this folder alone, twice, with Python 3.13 and with Python 3.14, and compared with their SHA-256 sums: all are the same. The tables themselves were taken out of the texts; every row was turned back into the numbers of its box and compared.

## What does not repeat to the byte

Nothing known. The head comments name the program that wrote the files first, and its maker; Lean keeps such a head inside the compiled file, so they stay as they are.

## Versions

Tried with Python 3.9 to 3.14. Lean 4.35.0, Mathlib at commit 56a005855ea1.
