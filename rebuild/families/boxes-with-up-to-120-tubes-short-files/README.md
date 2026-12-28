# Boxes in three parameters with up to 120 tubes: the short files

This folder writes 665,510 short Lean files of 37,188 boxes: the names `NRL1.*`, `NPBS3.*`, `NPBS3C.*`, `NPBS3P.*` and `NPBS3W.*` in the three lists in `names/`. They are used in inputs 24 to 27. (50 of them stand in the library too; the lists in `names/` leave them out and hold 665,460 names, and the program writes the 50 as well.)

## What the files say

Over a box in three real parameters the solutions of a system of polynomial equations are followed, each in a tube, and besides them one tube for the unknown `u`. 21,298 boxes hold nearly all of the 120 solutions (94 to 120), 14,665 a group of 1 to 12 that another box over the same place lacks. A box has these files (`<r>` is 1 or 2, the number of a root in the limit):

| file | here | content |
|---|---|---|
| `R<r>RecV1` | not in this folder | the numbers of all tubes of the box, 20 to 30 MB of text |
| `R<r>Ch<n>V1` | 364,323 | the tube test `tubeBC` on up to 10 of the tubes, computed by the kernel (`by decide +kernel`) |
| `R<r>Sep<n>V1` | 264,979 | the test that a tube lies apart from every later one (`sepRB`), for some of the tubes |
| `R<r>V1` | 36,208 | the tests put together step by step, a few more tests on the whole list of tubes, and the piece `piece` (type `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`) under the condition `hK`, that the box has 120 tubes: then no point of the chart has its parameters in the box and its `u` in the tube. A box with fewer tubes says this only together with the box that holds the others; the files above join them |

In some boxes of `NPBS3C` an `M` stands behind `R<r>`: there the tubes come from two sets of coordinates.

## How to call it

```
bash make.sh NRL1.NP05S.B1o128x101o512x105o256x1o128x1o512x1o256.R1V1 OUT
python3 program/box_files.py --list          # all names
python3 program/box_files.py --all OUT       # all files, about 2.3 GB, a few minutes
```

It needs Python 3 and nothing else, and it reads nothing from any other folder (`INPUTS.tsv`: none). One file takes about a second, nearly all of it for reading the tables.

## Where the data come from

The files of a box follow from the name of the box and from the way its tubes were shared out among the files. The whole of them has 2,407 forms (`data/forms.json.xz`), 703 ways to combine them (`data/styles.json.xz`) and one line for each box (`data/boxes.tsv.xz`). The tables were read out of the published texts.

## Same bytes

All 665,510 files were written with this program and compared with the published list of SHA-256 sums of the Lean texts: all are the same.

The heads of the files `R<r>V1` name the writing program, its maker and a file of numbers by their short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files `R<r>Ch<n>V1` import the numbers of the box and need 5 to 15 GB of memory each.
