# Joins of boxes with up to 120 tubes

This folder writes 29,968 Lean files, the names in the lists in `names/`: `NRL1.J*`, `NRL1.KJ*`, `NRL1.PS*`, `NRL1.PP.*`, `NRL1.KW*` and some of `NPBS3*`. They are used in inputs 24 to 27 and belong to the files of the folder boxes-with-up-to-120-tubes-short-files.

## What the files say

A box in three real parameters needs a tube around each of the 120 solutions of a system of polynomial equations. Where one box does not hold them all, several boxes are joined over their common part:

| list | files | content |
|---|---|---|
| `joined-boxes` | 16,523 | a box with 100 to 108 tubes, one with 12 and sometimes one with 1 to 8: the discs of the unknown `u` fit, no two tubes of different boxes meet, together they are 120. The last line is the piece (type `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`) that the covers above use |
| `pair-boxes` | 9,340 | boxes where two solutions come so close that they stand in one common tube: these tubes, their tests, and the piece of the box |
| `tubes-in-another-chart` | 861 | the four tubes of a box that are followed in another chart, as a family over the box, with a bound on one test quantity |
| `solutions-left-out` | 285 | one solution of a box is excluded on every part of the box |
| `further-files-of-boxes` | 2,930 | tube tests (`Ch`), tests that tubes lie apart (`Sep`) and last files of boxes that the other folder does not write |
| `kits` | 29 | kinds of tubes: programs of the equations, what they mean, tables of kinds, and a few lemmas |

All tests are calculations with whole numbers in Lean's kernel (`by decide +kernel`).

## How to call it

```
bash make.sh NRL1.PP.N5P1o128x1933o8192x215o256x1o128x1o8192x1o256R2P0V1 OUT
python3 program/fill.py data all OUT        # all files, 2.1 GB, some minutes
```

It needs Python 3 and nothing else, and it reads nothing from any other folder (`INPUTS.tsv`: none).

## Where the data come from

The texts differ from each other in few words. `data/` holds 433 templates and the words that change, as tables; `program/fill.py` puts them together again (the form of the tables is explained at its beginning). The tables were read out of the published texts, so this folder prints saved numbers; it does not search them again. Nearly all of the 41 MB are the tubes in `tubes-in-another-chart`.

## Same bytes

All files (and 106 more that stand in the library) were written with this program and compared with the published list of SHA-256 sums of the Lean texts: all are the same.

The heads of the files name the writing programs, their makers and files of numbers by their short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
