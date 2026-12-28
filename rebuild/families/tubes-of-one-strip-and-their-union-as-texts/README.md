# Tubes of one strip and their union: as texts

18,611 modules `S0LhN1.*` of input 33, all names in `texts.list`. (`S0LhN1.FamN` and `S0LhN1.C60.Cert` belong to the library
and are not counted here.) They follow one zero of the equations over a part of the masses, in one chart, by 194,497 tubes.
A tube is a box in two coordinates of the masses with a disc for a third parameter, and a small set around the zero over each
point of it. 181,605 of these tubes are leaves of the package `S0L1WN`; the other 12,892 are made here.
(The record files hold 13,409 records of the 13,405 leaves of this package; 517 of them stand in no list.)

| files | number | content |
|---|---|---|
| `S0LhN1.P1.*` | 13,405 | one tube a file: centre and approximate inverse as whole numbers, and the test of the tube, which Lean's kernel computes (`leaf_ok`) |
| `S0LhN1.R1.*` | 66 | up to 250 of these tubes a file as records: over every mass of the box exactly one zero lies in the tube, with bounds; and the condition `T1P` on the whole tube, one of the tests by which the proof closes a zero |
| `S0LhN1.WN*.*`, `S0LhN1.NS.*` | 5,081 | `G_`: lists of up to 400 tubes with these facts. `P0_`, `P1_`, ..: up to 48 inclusions a file between neighbouring tubes. `F_`: for every tube of a list its partners, and a plan, checked by the kernel, by which these partners and a list of outer boxes cover the faces of its box |
| `S0LhN1.AsmWN6`, `S0LhN1.AsmNS` | 2 | the lists joined to one family: 194,320 tubes, and 177 tubes of a band beside them |
| `S0LhN1.U.*` | 54 | the union of five parts: these two families, one family in each of two other charts, and a collar at the boundary. Neighbours hold the same zeros over all their common masses, because these masses are connected and one exact mass is checked. `S0LhN1.U.Union.union_core`: over the core of the region the zeros of all parts together are a closed set, isolated from every other zero and finite over each mass, with `T1P` at each of them; `union_ex`: there is one over every mass |
| `S0LhN1.C60.FamC`, `S0LhN1.C60.T60` | 2 | the test of a tube with 60 binary digits in place of 36, and the theorems for a family with both kinds |
| `S0LhN1.HordN2` | 1 | a condition on the boxes of these tubes, read off their whole numbers: each leg of a path through the masses meets the box in one piece; here for boxes whose first mass goes beyond 7/3 |

Programs wrote the leaves and the lists out of searched numbers; the modules of the union (`S0LhN1.U.*`) were written one by
one, a few of them printed by small programs. The texts are small, so they go out as they are.

## Size

All 18,611 texts, sorted by name, in one pack with a long window: 1.48 GB plain, .163 GB packed, 9 KB a file. The largest
texts have 3.9 MB plain.

## Compiling

Lean 4.35.0 with the options in `MAP.tsv`. The files read no data file and start no program.

## Heads

The stored head of a text names its maker and the program that wrote it. It stays, so every text has the sum of the list.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 18,611 files 5,206 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
