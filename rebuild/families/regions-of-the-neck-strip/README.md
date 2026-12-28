# The strip of the neck: its regions, written by one program

186,777 Lean texts of 6,115 regions come out byte for byte: 133,121 of 134,017 files of the package `PRST`, all 25,815 files of the package `SM1R`, 27,841 of 28,619 files of the package `K1RB`. Every text is compared with its published SHA-256 before it is put in place. The tables here take 22 MB; the texts themselves are about 35 GB. All of them stand below the theorem `HBN1I.R12.HLV1`, which gives the inputs 24 to 27. The other files of these packages (896 of `PRST`, 778 of `K1RB`) are among the texts of this release, in the folders `strip-of-the-neck-regions` and `strip-of-the-neck-windows` (all 1,674 in the pack `joined-small-families.19.tar.zst`).

## What a region says

A region is a box in three real parameters `(e, s, v)`; they fix the masses `m1`, `m2`, `m3` (with sum 1) and the number `t` of a normalized point (`CHTail.LN.Rel_LN`). The file `UReg` of a region holds the box as integers over 2^96 (`CSR` the centre, `HSR` the half widths). The name says where it lies: in `PRST.D01V01`, `T022V04b21N` or `N070V31` the first two digits after the letter belong to the band in `s`, the digits after `V` to one of 32 strips in `v`; further letters and digits name a part of such a box. In `SM1R.R51V09` the first digit after `R` is the band in `s`, the second the slab in `e`. In `K1RB` the regions `K..` and `P..` lie at the corner where `e` and `s` go to 0, the regions `Q..`, `RP..`, `RS..` and `K9b..` in the row `e` = 31/1024 to 95/1024 beside it, the digits after the letters are the slab in `s`. At the corner the base of a region is smaller than its box: the point must also lie in a box of the parameters of the chart NT (`inRP` in `UReg`), because `e` and `s` go to 0 together there.

Over one point of a region the equations have at most 120 solutions, counted with their weights and up to a change of sign. `PieceWZK` is the closing file of a region. It lists records that count 120 solutions together (`hk`), a covering of the region by the boxes of each class (`hcov`), and a certificate that the classes lie apart from each other (`hglue`); so these are all solutions, and each record carries a reason why its solution cannot belong to a point of the chart. The result is `piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)`: no point of the chart that satisfies the core conditions lies over the region with its two leading unknowns in the discs of the region (`memU`). The other files prepare these records; `MAP.tsv` says what each kind of file holds.

## How a region is written again

    python3 program/print_texts.py needs PRST.D01V01.PieceWZK      the leaves of the region
    bash make.sh PRST.D01V01.PieceWZK OUT                          all files of the region below OUT
    bash make.sh all OUT 32                                        all regions, 32 side by side

THE TEXTS OF THE LEAVES HAVE TO STAND THERE FIRST, here `OUT/NS1SE/S01VM08.lean` and 15 others, or below another folder that the variable `TEXTS` names. A *leaf* is a file with certified discs of single solutions over a larger box; its integers are read out of its text. Where two or three solutions may meet inside a region, one record holds them together (a joined class, files `W2R..` and `W3R..`); the numbers of these records lie in `data/joined.tsv.xz`, and for two solutions the three texts of the tube of the pair are read as well (`N3BW.W..`). The leaves are texts of this release (`INPUTS.tsv`: packages, numbers and folders; `names/needs.tsv.zst`: the leaves of every region). Those of the samples lie packed in `data/leaves`. THE LEAVES MUST HAVE THE PUBLISHED BYTES: the files `PRST.*.KP<n>`, `SM1R.*.KP<n>` and `K1RB.*.KP<n>` compare stored numbers with the files of `neck-tubes-from-their-boxes` and `solutions-followed-in-the-lower-neck` and fit only their published bytes (tried over the digits of a processor without AVX-512: all failed). So write those two folders on an AMD processor with AVX-512, as their pages say. A region is always written whole; calls for other files of the same region wait for it and find their text.

It needs `python3` (3.9 or newer), no further package and no compiler, and less than 1 GB of memory. A region takes 20 to 200 seconds on one processor, a region at the corner up to ten minutes, all together about 100 hours.

## Where the numbers come from

Everything is computed in whole numbers and fractions; no floating point enters a file, so the texts do not depend on the machine.

* `program/regions.py` (package `PRST` without its regions `N..`), `program/windows.py` (`SM1R`, the regions `PRST.N..`, most of `K1RB`), `program/pairs.py` (rows of `K1RB` where two solutions come close to each other), `program/corners.py` and `program/corners_early.py` (the regions `K..`): five editions of one program. For each class of solutions they cover the region by the boxes of that class, with cuts at their faces; they cut the discs down to the region, compute for each solution a list of comparison discs (some hundred quantities that do not depend on the chart), look for every pair of classes for one quantity whose discs are apart, and write all this as Lean text. They stop when a class does not cover the region or a pair cannot be told apart.
* `program/print_texts.py` builds the input table of a region, calls one of the five, and compares. In 717 regions finished files were rewritten once more, by small rules that change the form and not the statement (`REWRITE` in that file): the table of pairs of a closing file in pieces of 16 rows, 24 (or 16) checks in one, one form for all joined pairs, an import added or put in front, the split leaves of ten corner regions over the smaller base.

The regions were written over some days by some twenty editions of this program. Later editions gained new forms; with the switches in `data/options.tsv.xz` (`BSPCERT`, `SHORTCUTS`, `NOTIGHTX`, `NODIVR`, `NZKEY`, `NTCORNER`, `NTGPAR`) the five editions here write also what the earlier ones wrote.

## The tables

* `data/regions.tsv.xz`: a line for each region: its options, box, and the numbers of its rows.
* `data/rows.tsv.xz`: the rows: leaf file, number of the record, chart, class, box, and the bounds that are known for its sizes. A row belongs to one solution over one box and serves many regions.
* `data/kinds.tsv.xz`, `data/options.tsv.xz`, `data/nsrules.txt.xz`: the theorem files for each kind of leaf; the switches; the names of the solutions in two charts beside each other.
* `data/joined.tsv.xz`: the joined classes of two or three solutions: box, tube and the numbers of the comparison discs.
* `data/pair_tubes.tsv.xz`: for places where two solutions come close to each other: the integers of the tube that holds both.
* `data/numbers`: the integers of one leaf that a region of `PRST` reads as numbers.
* `data/sums.tsv.xz`: the first 16 digits of the SHA-256 of all texts.

## How this was tested

All regions were written by this folder on a plain Debian 13 (Python 3.13.5, no network, no compiler used) with 64 processes in two runs (the first was ended from outside by the memory watch of the machine after 1 h 20 min, the second wrote the rest in 0 h 09 min): 186,777 of 186,777 texts have the published SHA-256.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, compiled with `--threads=1 -DElab.async=false`. Compiling one region took some 20 to 40 processor minutes on average; regions whose name ends in `N` have some 400 files and took more than an hour. Lean reads nothing but the imported modules while it compiles a file.
