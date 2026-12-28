# Lifts where the ratio of the end masses is large, third part

This folder writes the 26,895 Lean files of the package `SymTMProd` (4.6 GB of text) out of tables of 26 MB, byte for byte as they were compiled. They are used in input 3, for the closed ends (`HREST.ClosedAllV1`).

The first two parts, the packages `HVRK`, `W0XF` and `W0XFC`, are given as texts. This folder needs nothing from them.

## What the files say

A record is a small box of two ratios of masses, `r2 = m2/m1` and `r3 = m3/m1`, with six polynomials around a root of the limiting equations, all in whole numbers. Over a record a curve of solutions can end in two ways, one for each sign;
each is a lift. The lifts here are those to which no positive masses belong, where the shorter tests of the first part were too coarse.

`SymTMProd.<batch>.E<n>` holds up to 10 lifts, 242,562 in 26,825 files. For each lift there is a namespace `R<k>` with the record, an enclosure of the product `bm5 * conj bm1` of two mass terms, a test of that enclosure on every cell of the box,
and theorem `deadP` (`HVRK.R5D.DeadOK5`): for no solution that the record describes is the mass ratio `m5/m1`, here `bm5 / bm1`, a positive real number. The test carries the errors of the unknowns along as symbols of
their own, so that they can cancel (`SymTM.MonoS2.stage1Sound_aff2`; in 368 files the older edition `SymTM.MonoS1.stage1Sound_aff`).

Another 70 files are of three rarer kinds. They are stored as they are.

## How to call it

```
bash make.sh SymTMProd.T01A20.E6 OUT       # one file: OUT/SymTMProd/T01A20/E6.lean
bash make.sh --part T01A20 OUT             # all files of one batch
bash make.sh --all OUT 8                   # all files, with 8 processes side by side
bash make.sh --list                        # all names
```

Plain Python 3 is enough, no numpy and no other package; nothing outside this folder is read. All files together take some 20 minutes of one processor.

## What is computed, and what the tables hold

Of a record the tables (`data/lifts/`, described in `program/tables.py`) hold its box, its twelve radii, a mark that says where its root is found, how its box is cut into cells, three powers of two, and the enclosure: two centres and two radii.
Computed are:

* The polynomials (`program/block.py`), 72 coefficients for each record. In 172,952 records they are the Taylor coefficients of order two of a root of six equations at the centre of the box, each rounded to the nearest whole number over 2^80.
  Newton's method finds the root with 256 binary places, beginning at the root of an earlier record of the file or at rough values of eight digits.
* In the other 69,610 records, near three equal masses, the polynomials were made in two steps, and `rounded_in_the_plane` repeats both. A square in the plane of the unknown `a2` was cut into equal parts; around the centre of a part the two ratios
  and the other unknowns are polynomials of order two in the two coordinates of that plane, their coefficients rounded to whole numbers over 2^80. These rounded polynomials are solved for the coordinates, exactly, in fractions, and put in, and the
  result is rounded again. The centre is not stored: it is the short binary number, or the third or fifth of one, next to the value of `a2` at the centre of the box.
* The enclosure over 2^80 from the stored one over 2^128 (2^64 in the older edition), and the boxes of the 3,294,538 cells from the trees.

The radii and the enclosures come from earlier computations; the cuts into cells come from a search for boxes on which the tests pass. They are not needed here and are not part of this folder: Lean checks every record and every cell again.

## The same bytes on every machine

All is computed in whole numbers and fractions. The rough values are read as decimal numbers and cut to 40 binary places. So every machine and every Python gives the same texts.

We made all 26,895 files with this folder and compared their SHA-256 with the published list: all are the same. Samples of every kind were made with Python 3.9 to 3.14, and on Debian 13 with nothing but its own Python: the same again.

## Compiling

Lean 4.35.0 and Mathlib as for the whole proof, with the files that a text imports on `LEAN_PATH`. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. While Lean compiles such a file it reads only the files that
it imports and starts no other program.

## What does not repeat to the byte

Nothing known. A line such as `-- c16_17_b2.jsonl line 332 sigma 0` names the list and the line from which a record was copied first, and the sign. The head comments name the programs that wrote the files first, and their makers; they are stored in the
compiled files and stay as they are.
