# The strip of the neck: windows and regions beside them

Of the 54,434 files of the packages `SM1R` and `K1RB`, 53,656 (all 25,815 `SM1R` and 27,841 of the 28,619 `K1RB`) are written by the program of the folder `regions-of-the-neck-strip`; the other 778 `K1RB` stay texts (`MAP.tsv`) and lie in the pack `joined-small-families.19.tar.zst` of this release, together with the 896 files `PRST` that stay texts in the folder `strip-of-the-neck-regions`.

The two packages have 54,434 Lean files, each with its SHA-256 in the list of the Lean sources; `texts.list` names all of them. `MAP.tsv` names the 778 that this folder gives as texts and says what each kind of them states. All of them stand below the theorem `HBN1I.R12.HLV1`, which gives the inputs 24 to 27.

* `SM1R`: 736 regions ("windows"), 25,815 files. In `SM1R.R51V09` the first digit after `R` is the band in `s`, the second the slab in `e`, the digits after `V` one of 32 strips in `v`.
* `K1RB`: 2,077 regions, 28,619 files. Letters and digits of the name give the place and the part of a box that was cut; the box itself stands in the file `UReg`.

## What a region says

The files have the same form as those of the folder `strip-of-the-neck-regions`. A region is a box in three real parameters `(e, s, v)`; they fix the masses `m1`, `m2`, `m3` (with sum 1) and the number `t` of a normalized point (`CHTail.LN.Rel_LN`). The box is given as integers over 2^96 (`UReg`: `CSR` the centre, `HSR` the half widths). Over one point of it the equations have at most 120 solutions, counted with their weights and up to a change of sign. `PieceWZK` is the closing file of a region: records that count 120 solutions together (`hk`), a covering of the region by the boxes of each class (`hcov`), and a certificate that the classes lie apart from each other (`hglue`); so these are all solutions, and each record carries a reason why its solution cannot belong to a point of the chart. The result is `piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)`: no point of the chart that satisfies the core conditions lies over the region with its two leading unknowns in the discs of the region (`memU`).

The other files of the region prepare these records. They read the certified discs of single solutions over larger boxes ("leaves": packages such as `NS1CR`, `NS1SE`, `NS1W2T3`, `PKQ`, `PKS`), cut them down to the region and compute the comparison discs from them. Where two solutions come so close that their discs cannot be told apart, they are held together as one record of weight two (`QP`, `YP`).

The files `K1RB.*.KP<n>` (and `SM1R.*.KP<n>`) compare stored numbers with the files of `neck-tubes-from-their-boxes` and `solutions-followed-in-the-lower-neck` and fit only their published bytes (tried over the digits of a processor without AVX-512: all failed). So write those two folders on an AMD processor with AVX-512, as their pages say.

## Where the numbers come from

A program in whole numbers writes all files of a region from the box and from the texts of the leaves that meet it. No floating point enters a file.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, compiled with `--threads=1 -DElab.async=false`. Compiling one region took some 40 processor minutes on average (477 hours for 742 build tasks, most of them windows).

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 54,434 files 778 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
