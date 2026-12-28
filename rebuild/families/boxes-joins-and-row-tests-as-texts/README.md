# Five packages as texts: small cells and their unions, chart pieces, single cells and bridges

These are texts, not a program: 52,974 Lean files of five packages. Each text has its SHA-256 in the list of the Lean sources. `texts.list` names them all, and `MAP.tsv` has one line for each kind of file: how many there are, which closing theorem reads them, the options with which they were compiled, and what such a file states. The texts themselves lie in one pack of the release, sorted by name, 704 MB (5.4 GB plain); `TEXTS.tsv.zst` beside them names pack and SHA-256 of every text.

| package | files | below | what the files are |
|---|---|---|---|
| `KWBD` | 12,379 | `D3ASM1.LastThmR23` (input 33) | small cells at common points of two touching boxes, and the groups in which these boxes are put together |
| `NF2O` | 15,423 | `SPSMGF.StageMGV3` (inputs 24 to 27) | chart pieces: a base root joined with a root of a second record |
| `NF2W` | 6,383 | `SPSMGF.StageMGV3` (inputs 24 to 27) | chart pieces of one body and one root on one cell |
| `R1B` | 13,664 | `D3ASM1.LastThmR23` (input 33) | cells with a single zero, their unions, covers of windows, bounds of zeros |
| `R23B` | 5,125 | `K2LRZ.ZD41RestV6` | bridges from the equations to straight-line programs |

`KWBD`, `R1B` and `R23B` have a few more files of the same first name in the library; `texts.list` holds only the files that belong here.

## How the files of a package hang together

* `KWBD`: `Z<union>v<n>_<k>` holds small cells at common points of two touching boxes, so that both boxes describe the same zeros; `Z<union>g<n>` makes a group out of boxes that lie together, `Z<union>m<n>` puts two groups together, `Z<union>U` is the name of the finished union.
* `NF2O`, `NF2W`: the name holds the boxes as six fractions, three for the middle and three for the half widths (`25o128` = 25/128); `B..` and `R1`, `R2` are the box and the root of the body, `E..` and `A..` the box of the partner or of the piece.
* `R1B.TCFC.TCFB1C<n>`: the certificate of one cell; the same name with `K`, `R`: checks computed by the kernel; `T`: the theorems on the tube; `F`, `H`, `DP`: the cell as the unions read it. `R1B.TCFU`: the unions.
* `R23B.CB2R<chart>`: one chart in many parts; each part writes the next registers of the program as polynomials of earlier ones, or states one output.

## What Lean reads while it compiles such a file

Nothing but the imported modules: all 52,974 texts were searched for commands that read a file or start a program, none has one.

## Comments

Most files begin with a stored comment that names the program that wrote them. In 6867 files some words of a comment are other ones here or are left out; the number of lines and everything outside the comments are as they were. `names/comments-changed.txt` names these files and says which kind of comment it is:

* 1742 files of `R1B`: a stored comment (a word about a page of notes). The compiled file differs from ours in this comment and in nothing else. The lines of the map say `stored head changed`.
* 5125 files of `R23B`: the plain comment above the imports. Lean does not store it, the compiled file is ours.

These texts have another SHA-256 than the list of sources; `TEXTS.tsv.zst` has the one of the text as it stands in the pack.

## How they were written

By programs, most of them out of the results of searches in floating point, `R23B` out of recorded straight-line programs; the numbers stand in the files themselves, and the proofs use only these numbers and exact tests. The programs are not in this folder: together the texts take less room than most of the tables of other families.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 52,974 files 40,916 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
