# Cells of the neck region in columns, with their shared leaves

33,332 files `CellUnion1.C.*`, `CellUnion1.OL.*` and two contacts. Nearly all of them stand below the inputs 24 to 27 of the main theorem, by way of `X5PinNFC.N_<cell>V1` and `HBN1I.R12.HLV1`; the two contact files stand below input 33.

## What a file says

The neck region is cut into boxes ("cells") in three real parameters. Cells that lie one behind the other along one parameter form a column and share their leaves.

* `CellUnion1.OL.<column>` holds the leaves of a column. A leaf is a box on which some solutions of the fibre equations are certified; the certificates themselves stand in the packages that the file imports (`NTW`, `N3BW`, `NPC5` and others). For each solution the file has a record `rec_<n>`: discs with integer centres and radii for its coordinates over the box, the facts that keep the chart valid, and the test that excludes the solution. `tl_<n>` is the record with its box, `en_<n>` the same discs in a short form for comparisons.
* `CellUnion1.C.<column>...` is one cell. `CS` and `HS` are its centre and half widths, `R0` in the first namespace the tube of the two unknowns `u2`, `u3` over the cell. For every solution the file lists the boxes that cover the cell (`cov_<n>`) and makes one record over the whole cell from them (`rec_<n>`). Solutions that come close to each other are kept together as one entry with a weight (`grp_<n>`). `hTin` places the solutions in the tube of the cell, `hTdisj` says that any two entries are apart, `hW` that the weights add up to the number of all solutions, 120.
* Long texts are cut into parts. `CellUnion1.OL.<column>_p<k>` are parts of a leaf file, which puts them together. Names `CellUnion1.OL.K...` with more letters or numbers behind the last `c` (`...cB`, `...cP02`, `...cG2N`) are parts of the text of one long cell; the file of the cell imports them. 68 cells are cut in this way.
* The last definition of a cell is `piece`, of type `PieceC (LeadCoreSU 1)`. Its content is the statement: no configuration of the lead core has its base point in the cell and its pair `(u2, u3)` in the tube.
* In some cells four solutions run to infinity. They are taken from a file of the package `PKHEsc`, and `piece` joins them to the other 116.
* `CellUnion1.SRQ1.J_...` and `CellUnion1.XCH.JX_...` are two contacts: at one mass of a common wall two pieces of covers hold the same solutions (`join`).

The definitions behind these files (`CellUnion1.RecUV1` to `RecUV10`, `EntBoxV1`, `GlueKindV1`, `PairPolyV1`, `PairMemUV1`, four files `CellUnion1.OL...V1` and some more) were written by hand and belong to the library.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/texts.py -l NAMES OUT PROCESSES      a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What the program does

The texts have 22 GB. `data/` holds them in .66 GB, in 344 blocks of whole columns, and the program puts them together again:

* The lists by which a cell keeps its solutions apart (`ez_`, `hu_`, `ezg_`, `ezq_`, `ezb_`, `ea_`, `hug_`, 4.4 million lists of up to 65 discs, and the list `Ds`) are not stored but computed: from the discs of the records in the leaf files, the box of the cell and the pairs in its own text, in exact whole numbers and fractions, rounded outward to multiples of 2^-128 (`program/discs.py`, `program/lists.py`). In the tables only a mark `«k»` stands in their place, with the numbers of the components that are written (they follow mostly from the list `rows` of the same text). 5,115 of these lists, and 304 of the 21,255 lists `Ds`, did not come out in the same way and stand in the tables as they are.
* All other numbers are stored: the discs of the records, the tubes, the pairs. Nothing is searched, and no test of the kernel is repeated. A number that stood shortly before is a short reference, a new one is written as it is or as the difference to the number at the same place of the last line of the same kind (`program/streams.py`).

Each block has three files: the words, the codes of the new numbers, their digits. `data/index.xz` says in which block a text stands.

The texts are the same byte for byte on every machine: whole numbers; one hull is made with + - * / and square roots on 64-bit numbers, one step after the other in a fixed order. No numpy, no library.

Every one of the 33,332 files was written once from these tables alone and held against the list of texts: all have the sum of the list. Two files of every form (132 of 71 forms) were written again under Debian 13 with its own Python 3.13, and on an Intel processor: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Which files they fit

These texts compare numbers with the files they import, and some of those files are written by programs in other folders. Two kinds fit only the published bytes of the files below them:

* `CellUnion1.OL.K...c` over the packages `NTW` and `NTS` (folder `solutions-followed-in-the-lower-neck`) and over `PKHL`, `PKIL` and `NTO` (folder `neck-tubes-from-their-boxes`),
* `CellUnion1.C.K...` over the package `N3BW` (folder `pairs-of-solutions-one-box`).

These programs write the published bytes on a processor with AVX-512. With the digits of a processor without it Lean accepts the files themselves, but not the texts above them: five texts of the two kinds here were tried over such files, all five were refused, and all five hold over the published ones. Whoever wants to compile the texts of this folder needs the published bytes below them.

## Versions and time

The program needs python3 (3.9 or later) and nothing else. A single file takes one to five seconds, most of it for reading a block, a file of a long cell up to a minute; all files take three hours of one processor, with half a gigabyte of memory a process at most.

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `-DElab.async=false`. Cells took about 90 to 150 processor seconds each in the cases that were measured, leaf files of a large column 360 to 530. A file reads nothing while it is compiled and starts no program.
