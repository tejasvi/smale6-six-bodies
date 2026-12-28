# Trees of boxes over a root box, their closings, and six small packages, as texts

This folder names 278,192 Lean modules that go out as texts, because the texts are short: 4.0 GB, 826 MB packed, for all of them. `texts.list` holds the names, one a line, sorted. Every text is held against the published list of SHA-256 sums of the Lean texts for the shorter closing text.

## How the files hang together

A zero of the system is followed over a root box of three parameters. The box is cut into cells. Each cell has a certificate (files `C147E.<name>c<n>` and `C147E.<name>b<n>`: they are not here; the program in the folder `cells-of-trees-over-root-boxes` writes them).

* `C147E.<name>s<n>` is one sub-tree: every leaf box lies in a cell whose certificate passed its check, and neighbouring cells are joined by bridges.
* `C147E.<name>T` puts the sub-trees together: the statement on the whole root box, and that the zero has there one of the properties by which later theorems exclude it (`T1P`, `TriHK` or `TriHoldQ`).
* `C147E.<name>k<n>` and `C147E.<name>k<n>p<n>` treat the hard cells one by one: for every pair of signs a test shows that the zero of the cell has such a property. That such a zero belongs to no solution of the problem is proved in other files.
* `C36E`, `C31E`, `C133E`, `C1819E`, `C22E`, `C8E` are small packages for other classes at their ends: boxes, certificates of small squares, links and lists of zeros.

All of `C147E` stands below the theorem `D3ASM1.LastThmR23` (input 33). For the six small packages the user named in `MAP.tsv` is the likely one, not looked up file by file.

## What to know

The heads of the texts name the programs, tables and makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file. What Lean reads while it compiles such a file: only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1.
