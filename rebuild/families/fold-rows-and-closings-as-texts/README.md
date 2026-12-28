# Rows of the fold, closings at the corners and their joins, as texts

This folder names 193,987 Lean modules that go out as texts, because the texts are short: about 5 GB packed for all of them. `texts.list` holds the names, one a line, sorted. Two kinds are above 12 KB a file: `E1FR.F2.PT` (about 41 KB packed) and `C14HS.K` (about 31 KB packed); `E1FR.EB` (587 files) and `CLUPLS.RC` (424 files) are above it too, the rest is far below.

All of them but one family belong to input 3; `CLU9907C` belongs to input 35 (its data modules `.D<number>` are written by the folder `trees-of-pairs-near-collinear-solutions`).

## How the families hang together

* `FLW494.KS`, `.K`, `.KX`, `.KT` are the certificates of single roots, pairs and triples. They are NOT in this folder, a program writes them (folder `root-certificates-in-three-parameters`).
* `FLW494.IT` takes the certificates of one part of a place together, `FLW494.QT` the parts of a place, `FLW494.BX` the branches of a task box, `FLW494.JC` and `FLW494.B0` the boxes of a cell.
* `E1FR.F2` does the same for the rows of the fold: `RB` the row and its box, `PT` one part, `EX` the exclusion of the zone that the certificates do not decide, `Row` the row.
* `C14HS.K` and `CLU5S.D`, `CLU5P`, `CLU5H`, `CLU5W`, `CLU5G`, `CLU5R` close what remains at single roots and at groups of five lifts: at the blocks found there every end of the class of masses with `m4 / m0` between 1/20 and 1 is excluded (`HDFIN.KW`). `CLU5S.D` holds the data for the modules `CLU5S.E`, which a search program writes (folder `search-of-end-boxes-for-single-lifts`).
* `CLUPLS` closes the certificates for pairs of roots at the corner, for every end mass.

## The texts

Every text is held against the published list of SHA-256 sums of the Lean texts for the shorter closing text. The heads of the texts name the programs and makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

112 of the modules were written by hand (last line of `MAP.tsv`): the checks and their meaning. They may stand in the library as well.

What Lean reads while it compiles such a file: only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1.
