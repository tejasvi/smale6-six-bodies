# Pair tests near the diagonal: as texts

83,415 Lean files of input 3 (all names that begin with `E1CRE.`), whose texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. Each text has its SHA-256 in the list of the Lean sources. None of them stands in the common library.

## What the files say

The files belong to 13,200 pairs of a record and a label. A record (`T1RA...`) is a small range of parameters in the diagonal window of the region E1 (`RCSA1.E1Part.Diag`); a label (the number behind `V4L` or `CAPL`) is the number of one case. Each pair has a folder of its own with three kinds of files:

* **`Data`** (13,200 files): the numbers, and nine short lemmas about them for the files beside it. The boxes of the first level come from the modules `E1CRP` of the same record; two more levels of trees in `Data` cut each of them further, and lists of constants belong to the boxes.
* **`C0`, `C1`, ...** (57,015 files): for each box of a part of the range the kernel computes the test of the second stage (`stage2PK`) on the numbers of `Data`, and it answers yes. In 56,627 of these files the test runs in a faster form (`FastEval1.S4FK`) with a proof that it says the same.
* **`Hok2`** (13,200 files): joins the parts. For every box of the first level (in some records only for the boxes that the module `E1CRP...BK` keeps) the finer boxes cover it, and every one of them passes. This is a premise of the theorem that excludes the label over the range (modules `E1CRK`), and through them of `RCSA1.E1OfDiagV1`.

The folders whose name begins with `V4L` hold the main part of the range, those with `CAPL` the part at its lower end.

## Why texts and not a program

The numbers of a record were found by a search over trees of boxes, in several editions of the program. The texts hold every number that Lean checks, and they fold up very well: 5.3 GB of text become 23 MB when the files are packed one kind behind the other, sorted by name, with a long window (`zstd -19 --long=27`).

## How it was tested

Every one of the 83,415 texts was read back out of the pack and held against its SHA-256 in the list: 83,415 right, none wrong, none missing.

## What Lean reads while it compiles such a file

The imported modules and nothing else. No file starts a program or reads a data file. The files were compiled with `--threads=1 -DElab.async=false`.

## Heads

The `Data` files keep their stored head, which names the program that wrote them. The other files have no comment.
