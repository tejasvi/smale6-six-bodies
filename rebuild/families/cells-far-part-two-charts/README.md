# Cells of the far part of input 25, two charts

These are texts, not a program: 1,162,231 Lean files. Each has its SHA-256 in the list of the Lean sources, but for 1,331 files that have a table of their own (see the next section). `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below the theorem `P3BHI1B.D3Final.V1`.

## 1,331 files with a shorter comment

In 1,331 files working notes were taken out of a comment, nothing else, so they have other sums than the list. `data/new_sums.tsv` gives for each of them the sum of the text published here and the sum of the text that was compiled. In 1,320 of them it is a plain comment, which Lean does not store: their compiled files stay the same. In eleven it is the head comment `/-! .. -/`, which Lean stores, so their compiled files have other bytes too: `NPAP1T.LiftP3V1`, `TailFarHypV1`, `TailFarPieceV1` to `TailFarPieceV4`, `TailPinHcPFeV1`, `TailPinHcPFeV2`, `TailPinNearV1`, `TailPinWRecV1` and `TailTripHcV1` (all under `NPAP1T`).

## What a file says

A region is cut into boxes ("cells") in three real parameters `w`, `q`, `t`. On a cell the equations have several classes of solutions. For the classes treated in the chart `ChPFe`:

* `ChPFe` is the chart: a straight-line program with seven polynomial outputs. `RowsPFeH` checks that its rows are the rows of the key that the other files use.
* `L<cell>_<class>` holds the certificates of one class, one for each part of the `w` interval, as integers: seven centres that are polynomials of degree at most six in the parameters (`cenSt`), an approximate inverse of the linear part with entries of degree at most three (`ySt`), radii (`radN`, `rinN`) and the box (`pcs`). The theorem `ok` is one test in integer arithmetic for the whole box at once, a parametric Krawczyk test, evaluated by the kernel (`decide +kernel`).
* `L<cell>_<class>H` turns the test into the statement: for all parameters of the box there are complex numbers inside the certified discs that solve the chart (`htube0`, `htube1`, ..).
* `RP<cell>_<class>_<part>` is the same solution as a short record of integers with centres of degree at most three. `cv` compares it with the certificate, `ts` holds its tests: one quantity stays away from zero with a sign that excludes the solution, the solution lies in the stated disc and rectangle.
* `H<cell>_<class>_<part>` states what follows for the solution (`ex`, `E`, `recG`, `rect`, `phPos`).
* A name that ends in `_B<number>` holds several records in one file.

`NPAP1T.MMF3B.<cell>.*` closes a cell: records and statements for the classes in the other charts, the discs that separate the classes, the lists over all classes, and `Piece`, the statement of the cell. The other names `NPAP1T.*` join these cells to the parts beside them.

## Where the numbers come from

They were searched, not derived. A program in floating point follows a known solution by Newton's method in small steps to the middle of the box, solves the chart at a set of nodes of the box, fits the seven centres to these values, takes an approximate inverse of the linear part, rounds everything to integers, and looks for radii with which the exact integer test passes. Where it fails, the `w` interval is cut into 4, 8 or 16 parts, and then `q` and `t` into 2, then 4 parts each. The texts hold the numbers that passed; nothing about the search enters the proof. A new search would give other numbers and prove the same statements, so the texts themselves are given here.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `-DElab.async=false`. In one measured cell the 36 certificate files, with 144 certificates, took 257 processor seconds together, their 36 `H` files 52.

## What does not repeat to the byte

Nothing known. 52 files drawn over all kinds of `NPAMMF3F` were compiled a second time and gave the same bytes.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,162,231 files 12,891 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
