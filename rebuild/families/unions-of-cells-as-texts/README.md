# Unions of cells: one tube for each solution near a limiting configuration

These are texts, not a program: 37,521 Lean files in 284 families, each file with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. The files `F2fbT.*` that many others import (kits and six files `Leaf`, 159 names) belong to the library.

## What the files say

A cell is a box of masses together with a tube around one solution; its certificate stands in another file (`T9KFE.Tip...`). The second part of a name, for instance `Z1423B` or `LbqCE`, is one family: the cells of one solution near a limiting configuration, in one chart, over one region of masses. The files of a family put its cells together:

* `Leaf` lists the cells with their numbers.
* `K..`, `X..`, `B..` and `BC..` show for touching cells that both tubes hold the same solution. `K..` computes this at one common mass, `X..` goes through a third cell, `BC..` through a larger cell around a small one, `B..` through a larger copy of one of the two cells.
* `N..` joins the cells along a tree, two finished unions at a time, and `Top` holds the theorem: one tube over one closed set of masses.
* `Sh..` and `Sheet` show that the union holds exactly one solution over each of its masses. `Sub..` says that every single cell lies in the union.
* `CovC`, `CovP..`, `CovT`, `CovM` show that a whole region of masses, given by polynomial inequalities, lies in the masses of the union. The parts of the cutting tree are checked by the kernel.
* `Walls`, `Glue`, `Part` and a few more put the unions of several charts together.

All tests are calculations with whole numbers in Lean's kernel (`by decide +kernel`).

## Size

Measured on 368 files of six families: 61 KB plain and 2.2 KB packed a file (sorted by name, `zstd -19 --long=27`); some 0.1 GB packed for all.

## Why texts

Packed the texts take little room. The program that wrote them reads the numbers of the cells out of the files of the cells and a list of touching pairs for each family, and it was changed several times while the families were made; the texts are the shorter and the safer way.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Comments

The comment at the head of a file names the writing program and its maker by their short names.
