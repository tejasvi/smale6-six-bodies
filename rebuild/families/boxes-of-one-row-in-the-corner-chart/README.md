# Boxes of one row in the corner chart

These are texts, not a program: 23,402 Lean files of the package `KBoxR3H2`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them. Packed they take about 0.01 GB together, some 0.5 KB a file (33 KB plain; neighbouring files are nearly equal).

## What a file says

The configurations of one row are covered by boxes in a chart with four real parameters. A name holds the cell (`C0027W`), the choice of orientation (`O428`), the leaf of an outer tree (`L47`) and the number of a part of the tree below that leaf (`C125`). A file with a part number covers one subtree:

* `e0`, `e1`, ..: leaves. An integer test with 512-bit numbers (`kokBoxLB`, checked by the kernel) shows that a combination of the equations has one sign on the whole leaf;
* `n0`, `n1`, ..: nodes. Two boxes that share a face are joined;
* `hq`: the statement for the whole subtree. At every point of its box the property `TreePtPC` holds for the signs in the statement.

A file without a part number joins the parts of one leaf, and `C0027.O0` the leaves.

## The stored heads

The comment at the top of a file names the table of records that the leaves came from. In our stored files it stands there with the folder in which it lay. In the texts that go out the folder is left out, only the name of the table stays (the same number of lines, nothing else changed). The compiled files are not touched by this.

## Where the numbers come from

They were searched: a program halves a box until one of a list of combinations of the equations keeps its sign on it, and writes down which one.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
