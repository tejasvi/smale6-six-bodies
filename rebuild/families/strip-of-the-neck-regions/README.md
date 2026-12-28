# The strip of the neck: 3,400 regions

Of the 134,017 files of the package `PRST`, 133,121 are written by the program of the folder `regions-of-the-neck-strip`; the other 896 stay texts (`MAP.tsv`) and lie in the pack `joined-small-families.19.tar.zst` of this release, together with the 778 files `K1RB` that stay texts in the folder `strip-of-the-neck-windows`.

The package has 134,017 Lean files, each with its SHA-256 in the list of the Lean sources; `texts.list` names all of them (17.8 GB together). `MAP.tsv` names the 896 that this folder gives as texts and says what each kind of them states. All of them stand below the theorem `HBN1I.R12.HLV1`, which gives the inputs 24 to 27.

## What a region says

A region is a box in three real parameters `(e, s, v)`; they fix the masses `m1`, `m2`, `m3` (with sum 1) and the number `t` of a normalized point (`CHTail.LN.Rel_LN`). The name says where it lies: in `PRST.D01V01`, `T022V04b21N` or `N070V31` the first two digits after the letter belong to the band in `s`, the digits after `V` to one of 32 strips in `v`; further letters and digits name a part of such a box. The file `UReg` of a region holds the box itself as integers over 2^96 (`CSR` the centre, `HSR` the half widths).

Over one point of a region the equations have at most 120 solutions, counted with their weights and up to a change of sign. `PieceWZK` is the closing file of a region. It lists records that count 120 solutions together (`hk`), a covering of the region by the boxes of each class (`hcov`), and a certificate that the classes lie apart from each other (`hglue`); so these are all solutions, and each record carries a reason why its solution cannot belong to a point of the chart. The result is `piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)`: no point of the chart that satisfies the core conditions lies over the region with its two leading unknowns in the discs of the region (`memU`).

The other files of the region prepare these records. They read the certified discs of single solutions over larger boxes ("leaves": packages such as `NS1CR`, `NS1SE`, `NS1W2T3`, `NS1C5L`, `NS1Z4`, `PKQ`, `PKS`, `NTS`), cut them down to the region and compute the comparison discs from them.

The files `PRST.*.KP<n>` compare stored numbers with the files of `neck-tubes-from-their-boxes` and `solutions-followed-in-the-lower-neck` and fit only their published bytes (tried over the digits of a processor without AVX-512: all failed). So write those two folders on an AMD processor with AVX-512, as their pages say.

## Where the numbers come from

A program in whole numbers writes all files of a region from the box and from the texts of the leaves that meet it. Nothing is searched at random and no floating point enters a file.

One edition of the program is given here, to be read, and to be run for one region: `bash make.sh PRST.D01V01.PieceWZK OUT` writes all files of the region `D01V01` below `OUT` in about a minute (Python 3, standard library only; it reads nothing from outside this folder), and more files beside them: parts that the final form of the region has packed together.

* `program/region.py` with `program/lib` is the edition that wrote the regions of the kinds `D` and `T` in the bands 1 to 7. In a test it wrote 44 of these regions again, 1,873 files, every one byte for byte as in the list; four more, whose names end in `N`, stopped, because they need a further option. The regions of the bands 8 to 12 and those of kind `N` were written with later editions of the same program; these are given in the folder `regions-of-the-neck-strip`.
* `data/D01V01.tsv` is the input table of the region: its box, and one line for each solution over a larger box that is used: Lean file, number of the record, chart, class, box, and the signs that are known. `data/leaves` holds these Lean files; they are texts of this release (packages `NS1CR`, `NS1C5L`, `NS1SE`, `NS1W2T3`, `NS1Z4`, `PKQ`).
* What it does: for each class of solutions it covers the region by the boxes of that class, with cuts at their faces; it cuts the discs down to the region, computes for each solution a list of comparison discs (some hundred quantities that do not depend on the chart), looks for every pair of classes for one quantity whose discs are apart, and writes all this as Lean text. It stops when a class does not cover the region or a pair cannot be told apart; then the region has to be cut.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1, compiled with `--threads=1 -DElab.async=false`. Compiling one region took 22 processor minutes on average (593 hours for 1,635 build tasks, those that were refused included); regions whose name ends in `N` have some 400 files and took more than an hour.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 134,017 files 896 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
